"""Exact histogram frequencies among distinct Kaprekar subtraction results."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb


@cache
def factor_excesses(slots, value):
    """Sum of (factor - 1) for each ordered factorization into positive slots."""
    if value < 1:
        return ()
    if slots == 0:
        return (0,) if value == 1 else ()
    return tuple(factor - 1 + rest
                 for factor in range(1, value + 1) if value % factor == 0
                 for rest in factor_excesses(slots - 1, value // factor))


def polynomial_choose(top, k):
    if top < 0:
        return (-1) ** k * comb(k - top - 1, k)
    return comb(top, k)


@cache
def kernel(active, free, cap, value, polynomial):
    if polynomial:
        return sum(polynomial_choose(cap - excess + free, free)
                   for excess in factor_excesses(active, value))
    return sum(comb(cap - excess + free, free)
               for excess in factor_excesses(active, value) if excess <= cap)


@cache
def window_terms(base):
    """Group equal summands from the four endpoint conditions and their shifts."""
    s, r = base // 2, (base + 1) // 2
    terms = Counter()
    for a, d in product(range(1, s + 1), repeat=2):
        broad = set(range(min(a - 1, d), r))
        active = set(range(max(a - 1, d), s))
        for low, high in product((0, 1), repeat=2):
            allowed = broad
            if low:
                if a >= base - a or d > a:
                    continue
                allowed = allowed.intersection(range(d, a + 1))
            if high:
                if d >= base - d or a > d:
                    continue
                allowed = allowed.intersection(range(a - 1, d))
            active_count = len(allowed & active)
            free = len(allowed) - active_count
            order = low + high
            for shift in range(order + 1):
                terms[active_count, free, shift] += (-1) ** (order - shift) * comb(order, shift)
    return tuple((a, f, j, weight) for (a, f, j), weight in terms.items() if weight)


def level(base, m, size, *, polynomial=False):
    """Count classes of a specified size at half-width m, or evaluate their eventual polynomial."""
    if base < 2 or m < 0 or size < 0:
        raise ValueError("The base must be at least two, with nonnegative half-width and class size.")
    rank = (base + 1) // 2
    result = int(size == 1)
    if m >= 1 or polynomial:
        result += sum(len({x for x in (j + 1, base - j) if 1 <= x < base}) == size
                      for j in range(rank))
    if m >= 2 or polynomial:
        result += sum(weight * kernel(a, f, m - 2, size - shift, polynomial)
                      for a, f, shift, weight in window_terms(base))
    return result


def positional(base, digits):
    number = 0
    for digit in digits:
        number = base * number + digit
    return number


def subtractions(base, width):
    return {positional(base, reversed(row)) - positional(base, row)
            for row in combinations_with_replacement(range(base), width)}


def from_gaps(base, width):
    m = width // 2
    places = [base ** (width - j - 1) - base ** j for j in range(m)]
    return {sum(x * weight for x, weight in zip(reversed(row), places))
            for row in combinations_with_replacement(range(base), m)}


def digits(base, width, value, padded):
    counts = [0] * base
    while value:
        value, digit = divmod(value, base)
        counts[digit] += 1
    if padded:
        counts[0] += width - sum(counts)
    return tuple(counts)


def main():
    direct_count = pairs = comparisons = leading_checks = 0
    for base in range(2, 13):
        for width in range(21 if base <= 8 else 15):
            m = width // 2
            values = from_gaps(base, width)
            if width <= (12 if base <= 5 else 8):
                assert values == subtractions(base, width)
                direct_count += comb(width + base - 1, base - 1)
            assert len(values) == comb(m + base - 1, base - 1)
            for padded in (False, True):
                histograms = Counter(digits(base, width, x, padded) for x in values)
                sizes = Counter(histograms.values())
                for v in range(max(sizes) + 6):
                    assert level(base, m, v) == sizes[v], (base, width, padded, v)
                    if m >= v + 1 and m >= 2:
                        assert level(base, m, v, polynomial=True) == sizes[v]
                    if base == 2:
                        assert sizes[v] == (m + 1 if v == 1 else 0)
                    if base == 3 and m >= 2:
                        assert sizes[v] == {1: 3 + comb(m - 2, 2), 2: 2 * (m - 2), 3: 1}.get(v, 0)
                    comparisons += 1
            pairs += 1
        if base >= 4:
            rank = (base + 1) // 2
            for v in range(1, 26):
                degree = rank if v == 1 else rank - 1
                row = [level(base, m, v) for m in range(v + 1, v + degree + 5)]
                for _ in range(degree):
                    row = [y - x for x, y in zip(row, row[1:])]
                assert row == [1 + int(v == 2)] * 4
                leading_checks += 1
    table = [level(10, 4, v) for v in range(1, 6)]
    assert table == [77, 146, 52, 40, 6]
    assert sum(table) == 321 and sum(v * n for v, n in enumerate(table, 1)) == 715
    print(f"Direct subtraction covered {direct_count:,} input digit multisets.")
    print(f"Checked {comparisons:,} level counts across {pairs} base-width pairs and both zero conventions.")
    print(f"Checked {leading_checks} eventual degrees and top coefficients by finite differences.")
    print("Decimal widths eight and nine, class sizes one through five:", *table)


if __name__ == "__main__":
    main()
