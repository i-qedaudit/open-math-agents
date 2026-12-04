"""Histogram power sums for distinct Kaprekar subtraction results, using integer arithmetic."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, factorial


@cache
def coefficients(power):
    """Coefficients of (x+1)^power in binomial(x, j), by finite differences."""
    row = [(j + 1) ** power for j in range(power + 1)]
    result = []
    while row:
        result.append(row[0])
        row = [b - a for a, b in zip(row, row[1:])]
    return tuple(result)


@cache
def active_polynomial(active, power):
    if active == 0:
        return (1,)
    previous = active_polynomial(active - 1, power)
    factor = coefficients(power)
    result = [0] * (len(previous) + len(factor) - 1)
    for i, x in enumerate(previous):
        for j, y in enumerate(factor):
            result[i + j] += x * y
    return tuple(result)


@cache
def capped_sum(bins, active, power, cap):
    return sum(c * comb(cap + bins, bins + i)
               for i, c in enumerate(active_polynomial(active, power)))


@cache
def terms(base, k):
    """Combine endpoint and multinomial contributions that use the same capped sum."""
    s, r = base // 2, (base + 1) // 2
    weights = Counter()
    for a, d in product(range(1, s + 1), repeat=2):
        broad = set(range(min(a - 1, d), r))
        active = set(range(max(a - 1, d), s))
        for t in range(k + 1):
            for l in range(k - t + 1):
                u = k - t - l
                allowed = broad
                if l:
                    if a >= base - a or d > a:
                        continue
                    allowed = allowed.intersection(range(d, a + 1))
                if u:
                    if d >= base - d or a > d:
                        continue
                    allowed = allowed.intersection(range(a - 1, d))
                signature = len(allowed), len(allowed & active), t
                weights[signature] += comb(k, t) * comb(k - t, l)
    return weights


def moment(base, m, k):
    if base < 2 or m < 0 or k < 0:
        raise ValueError("Use a base of at least two and nonnegative half-width and power.")
    if m == 0:
        return 1
    rank = (base + 1) // 2
    singles = sum(len({z for z in (j + 1, base - j) if 1 <= z < base}) ** k
                  for j in range(rank))
    result = 1 + singles
    if m >= 2:
        for (bins, active, power), multiplier in terms(base, k).items():
            result += multiplier * capped_sum(bins, active, power, m - 2)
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
        rank, h = (base + 1) // 2, base // 2 - 1
        for width in range(21 if base <= 8 else 15):
            m = width // 2
            values = from_gaps(base, width)
            if width <= (12 if base <= 5 else 8):
                assert values == subtractions(base, width)
                direct_count += comb(width + base - 1, base - 1)
            assert len(values) == comb(m + base - 1, base - 1)
            expected = [moment(base, m, k) for k in range(7)]
            for padded in (False, True):
                freq = Counter(digits(base, width, x, padded) for x in values)
                assert expected == [sum(size ** k for size in freq.values()) for k in range(7)]
                distinct = sum(comb(size, 2) for size in freq.values())
                assert 2 * distinct + len(values) == expected[2]
                if base == 2:
                    assert distinct == 0
                if base == 3:
                    assert distinct == (2 * m - 1 if m >= 2 else 0)
                comparisons += len(expected)
            pairs += 1
        for k in range(6):
            degree = rank + k * h
            top_difference = factorial(k) ** h if k else base // 2
            row = [moment(base, m, k) for m in range(2, degree + 6)]
            for _ in range(degree):
                row = [b - a for a, b in zip(row, row[1:])]
            assert row == [top_difference] * 4
            leading_checks += 1
    print(f"Direct subtraction covered {direct_count:,} input digit multisets.")
    print(f"Checked {comparisons:,} power sums across {pairs} base-width pairs and both zero conventions.")
    print(f"Verified {leading_checks} predicted degrees and leading coefficients by finite differences.")
    decimal = [moment(10, 4, k) for k in range(5)]
    distinct = (decimal[2] - decimal[1]) // 2
    print("Decimal width eight power sums for k = 0 through 4:", *decimal)
    print(f"Matching unordered pairs at decimal width eight: {distinct} of {comb(decimal[1], 2):,}.")


if __name__ == "__main__":
    main()
