#!/usr/bin/env python3
"""Count complementary digit ranges and check the odd-base periodic construction."""
from itertools import product
from math import gcd
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "OddFixedPointInequality"))
from OddInequalityChecks import subtraction, histogram, tied_pairs


def lift(core, t, s=1):
    h = [s, *core*t]
    h[-1] += s
    return tuple(h)


def block_formula(core, t):
    mass = sum(core)
    cut = {}
    running = 0
    for i, copies in enumerate(core[:-1], 1):
        running += copies
        cut[running] = i
    B = len(core)
    out = []
    for j in range(1, t//2+1):
        out.append((j*B, (t-j)*B+1))
    for w, i in cut.items():
        if mass-w not in cut:
            continue
        for j in range(t):
            if 2*(j*mass+w) <= t*mass:
                out.append((j*B+i, (t-1-j)*B+cut[mass-w]+1))
    return sorted(out)


def test_all_cuts():
    vectors = 0
    pairs = 0
    for B in range(1, 8):
        for core in product((1, 2, 3), repeat=B):
            d = len(tied_pairs(lift(core, 1)))
            mass = sum(core)
            partial = 0
            midpoint = False
            for h in core[:-1]:
                partial += h
                midpoint |= 2*partial == mass
            for t in (1, 2, 3, 5, 6, 9):
                calc = block_formula(core, t)
                for s in (1, 3):
                    assert calc == tied_pairs(lift(core, t, s))
                remainder = 0 if midpoint else t//2
                assert len(calc) == t*d+remainder
                assert divmod(len(calc), t) == (d, remainder)
                vectors += 1
                pairs += len(calc)
    return vectors, pairs


def check_cycles():
    cycles = members = 0
    for v in range(1, 6):
        B = 2**v
        for k in range(v+1, min(10, v+6)):
            mass = 2**k+1
            core = (2,)*(B-1)+(mass-2*(B-1),)
            for t in (1, 3, 5, 7, 9):
                b = t*B+1
                h = lift(core, t)
                start = subtraction(h)
                n = start
                seen = set()
                cuts = [(r*B, (t-r)*B+1) for r in range(1, t//2+1)]
                for _ in range(k):
                    assert n not in seen
                    seen.add(n)
                    counts = histogram(n, b)
                    assert sum(counts) == t*mass+2
                    assert all(counts) and counts[0] == 1 and counts[-1] >= 2
                    assert tied_pairs(counts) == cuts
                    for r, (i, u) in enumerate(cuts, 1):
                        assert sum(counts[:i+1]) == sum(counts[u:]) == 1+r*mass
                    n = subtraction(counts)
                assert n == start
                cycles += 1
                members += len(seen)
    return cycles, members


def orbit(start, b, width, period):
    values = []
    n = start
    for _ in range(period):
        assert n not in values
        h = histogram(n, b)
        assert sum(h) == width and h[0] == 1 and h[-1] > h[0]
        assert all(h) and gcd(*h[1:-1], h[-1]-h[0]) == 1
        values.append(n)
        n = subtraction(h)
    assert n == start
    return values


def check_two_cycles():
    comparisons = phases = 0
    for k in range(5, 10):
        q = 2**(k-5)
        m = 2**k+1
        first = (2,)*7+(m-14,)
        second = (3, 8*q-6, 4, 16*q-2, 4, 8*q-6, 3, 1)
        base = orbit(subtraction(lift(second, 1)), 9, m+2, k)
        for t in (1, 3, 5, 7):
            b = 8*t+1
            width = t*m+2
            a = orbit(subtraction(lift(first, t)), b, width, k)
            c = orbit(subtraction(lift(second, t)), b, width, k)
            assert set(a).isdisjoint(c)
            for j, (x, y, z) in enumerate(zip(a, c, base, strict=True)):
                assert len(tied_pairs(histogram(x, b))) == t//2
                base_hist = histogram(z, 9)
                assert tied_pairs(base_hist) == ([(5, 8)] if j == 0 else [])
                core = (*base_hist[1:-1], base_hist[-1]-1)
                yh = histogram(y, b)
                assert yh == lift(core, t)
                pairs = tied_pairs(yh)
                assert pairs == block_formula(core, t)
                assert len(pairs) == t//2+(t if j == 0 else 0)
            comparisons += 1
            phases += 2*k
    return comparisons, phases


def check_literal(b, word, width, period, expected, first_pair, mass):
    start = int(word, b)
    nums = orbit(start, b, width, period)
    bad = [j for j, n in enumerate(nums) if tied_pairs(histogram(n, b))]
    assert bad == expected
    h = histogram(start, b)
    i, u = first_pair
    assert (i, u) in tied_pairs(h) and sum(h[:i+1]) == sum(h[u:]) == mass
    return len(nums)


if __name__ == "__main__":
    n, ties = test_all_cuts()
    print(f"Verified {n:,} lifted count vectors and all {ties:,} tied pairs.")
    n, members = check_cycles()
    print(f"Ordinary integer subtraction verified {n:,} cycles and every tie of their {members:,} members.")
    n, members = check_two_cycles()
    print(f"Verified {n} pairs of disjoint cycles of equal width and period across {members} integer phases.")
    literals = [(17, "GFEEEDCBAA987666543222220GGGGGFEEEEEDCBAAA9876654322211", 55, 25, [0, 11], (6, 11), 22),
                (33, "WVUTSSSSSSSSRQPONMLKKJIHGGGGGFEDCBA98765444320WWWVUTSSSRQPONMLKJIHGGGGGFEDCCBA98765444444443211",
                 95, 16, [0], (12, 21), 35)]
    for b, word, width, k, phases, pair, mass in literals:
        check_literal(b, word, width, k, phases, pair, mass)
        print(f"Base {b}: width {width}, least period {k}, violating phases {phases}, first equal count {mass}.")
