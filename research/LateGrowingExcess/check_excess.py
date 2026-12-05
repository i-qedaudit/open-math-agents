"""Exact arithmetic checks for late-growing permutations and their two excess constants."""
import argparse
from fractions import Fraction
from collections import Counter
from itertools import combinations
from math import comb, factorial, isqrt
from pathlib import Path


def weak_counts(m):
    """Append one letter at a time and count words with nonnegative prefix sums."""
    alphabet = [2 * i + 1 - m for i in range(m)]
    full = (1 << m) - 1
    totals = [0] * (full + 1)
    counts = [1] + [0] * full
    for mask in range(1, full + 1):
        low_bit = mask & -mask
        totals[mask] = totals[mask ^ low_bit] + alphabet[low_bit.bit_length() - 1]
        if totals[mask] >= 0:
            counts[mask] = sum(counts[mask ^ (1 << i)] for i in range(m) if mask & (1 << i))
    for mask in range(1, full + 1):
        if totals[mask] != 0:
            continue
        block = mask
        pointed = 0
        while block:
            if totals[block] == 0:
                pointed += factorial(block.bit_count()) * counts[mask ^ block]
            block = (block - 1) & mask
        assert mask.bit_count() * counts[mask] == pointed
    return counts[full]


def check_pair_classes(m):
    n = m // 2
    for k in range(n + 1):
        observed = Counter()
        for chosen in combinations(range(m), k):
            selected = set(chosen)
            e = int(m % 2 == 1 and 2*n in selected)
            singles = sum((i in selected) != (i+n in selected) for i in range(n))
            observed[e, singles] += 1
        predicted = {}
        for e in range(m%2 + 1):
            for j in range(k+1):
                remainder = k-e-j
                if remainder < 0 or remainder % 2:
                    continue
                t = remainder // 2
                v = n-j-t
                if v >= 0:
                    predicted[e, j] = factorial(n) * 2**j // (factorial(t)*factorial(j)*factorial(v))
        assert observed == predicted
        for (e, j), weight in predicted.items():
            if (e, j+2) in predicted:
                t = (k-e-j)//2
                v = n-t-j
                assert weight*4*t*v == predicted[e, j+2]*(j+1)*(j+2)


def check_lattice_coefficients():
    for m in range(1, 14):
        counts = [1]
        for s in range(1, 9):
            updated = [0] * (len(counts)+m-1)
            for index, coefficient in enumerate(counts):
                for letter in range(m):
                    updated[index+letter] += coefficient
            counts = updated
            if s*(m-1) % 2 == 0:
                target = s*(m-1)//2
                formula = sum((-1)**j * comb(s, j) * comb(target-j*m+s-1, s-1)
                              for j in range(min(s, target//m)+1))
                assert formula == counts[target]


def density(s):
    if s == 1:
        return Fraction(1)
    numerator = sum((-1)**j * comb(s, j) * (s - 2*j)**(s - 1) for j in range(s//2 + 1))
    return Fraction(numerator, 2**(s-1) * factorial(s-1))


def square_root_bounds(x):
    scale = 10**12
    lower = isqrt(x.numerator * scale**2 // x.denominator)
    return Fraction(lower, scale), Fraction(lower+1, scale)


def arctan_reciprocal_bounds(q):
    """Alternating series with eight terms, then one more positive term."""
    partial = sum(Fraction((-1)**k, (2*k+1) * q**(2*k+1)) for k in range(8))
    return partial, partial + Fraction(1, 17 * q**17)


def constant_bounds(n):
    assert n >= 2 and n % 2 == 0
    a, b = arctan_reciprocal_bounds(5)
    c, d = arctan_reciprocal_bounds(239)
    pi_lo, pi_hi = 16*a - 4*d, 16*b - 4*c  # Machin's identity
    assert 3 < pi_lo < pi_hi < 4

    coefficients = [density(s) / s for s in range(1, n+1)]
    assert coefficients[:4] == [1, Fraction(1,2), Fraction(1,4), Fraction(1,6)]
    assert all(v > 0 for v in coefficients)
    full, even = sum(coefficients), sum(coefficients[1::2])
    upper_gaussian = square_root_bounds(6 / (pi_lo*n))[1]
    all_lower = 2 * square_root_bounds(6 / (pi_hi*(n+1)))[0]
    even_lower = square_root_bounds(6 / (pi_hi*(n+2)))[0]
    shape_error = Fraction(3,10) * upper_gaussian / n
    cutoff_error = Fraction(48, n**3)
    lobes_error = Fraction(1, 3**n)
    total_error = shape_error + cutoff_error + lobes_error
    return ((full + all_lower - total_error, full + 2*upper_gaussian + lobes_error),
            (even + even_lower - total_error, even + upper_gaussian + lobes_error))


def outward(x, places, upper=False):
    scale = 10**places
    scaled = x * scale
    part = -((-scaled.numerator) // scaled.denominator) if upper else scaled.numerator // scaled.denominator
    return f"{part//scale}.{part%scale:0{places}d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oeis-table", type=Path)
    args = parser.parse_args()
    values = [1, 1, 3, 7, 35, 139, 1001, 5701, 53109, 402985, 4605271, 43665667, 589809987]
    for m, expected in enumerate(values, start=1):
        assert weak_counts(m) == expected
    print("Prefix counts and the pointed recurrence agree on every zero-sum subalphabet through m=13.")
    if args.oeis_table:
        table = dict(tuple(map(int, line.split())) for line in args.oeis_table.read_text().splitlines()
                     if line and not line.startswith("#"))
        assert all(table[m] == a for m, a in enumerate(values, start=1))
        print("All 13 directly computed counts agree with the supplied OEIS table.")
        for m in [24, 25, 26, 27]:
            if m in table:
                excess = m * (Fraction(table[m], factorial(m-1)) - 1)
                print(f"m={m}, m times the excess = {float(excess):.6f}")
    for m in range(1, 16):
        check_pair_classes(m)
    check_lattice_coefficients()
    print("Pair-occupancy counts and switching identities agree through m=15. Lattice coefficients agree through m=13, s=8.")
    for label, interval in zip(["odd", "even"], constant_bounds(512)):
        lo, hi = interval
        print(f"{label} constant: {outward(lo, 5)} < C < {outward(hi, 5, upper=True)}")


if __name__ == "__main__":
    main()
