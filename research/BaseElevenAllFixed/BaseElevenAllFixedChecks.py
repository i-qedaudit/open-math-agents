"""Independent checks by ordinary base-eleven integer subtraction.

Run with Python 3. Only the standard library is required.
"""
from itertools import combinations_with_replacement
from math import comb

BASE = 11
DIGITS = "0123456789A"


def value(word):
    n = 0
    for digit in word:
        n = BASE * n + digit
    return n


def digits(n):
    word = []
    while n:
        n, digit = divmod(n, BASE)
        word.append(digit)
    return tuple(reversed(word))


def subtract_sorted(ascending):
    return value(reversed(ascending)) - value(ascending)


def step(n):
    return subtract_sorted(sorted(digits(n)))


def special(width):
    if width == 2:
        yield (3, 7)
    if width >= 8 and width % 4 == 0:
        k = (width - 8) // 4
        yield (7,) + (6,) * k + (4, 3) + (2,) * k + (1,) + (8,) * (k+1) + (7, 6) + (4,) * (k+1)
    if width > 0 and width % 9 == 0:
        t = width // 9
        upper = (9,) * t + (7,) * t + (5,) * t + (2,) * (t-1) + (1,)
        lower = (8,) * t + (5,) * t + (3,) * t + (1,) * (t-1) + (2,)
        yield upper + (10,) * t + lower


def regular_parameters(width):
    for c in range(1, width // 9 + 1):
        for e in range(1, width // 4 + 1):
            remainder = width - 9*c - 4*e - 2*min(c, e)
            if remainder >= 2 and remainder % 2 == 0:
                yield remainder // 2, c, e


def predicted(width):
    fixed = set()
    for word in special(width):
        n = value(word)
        assert len(word) == width and digits(n) == word and step(n) == n
        fixed.add(n)
    for s, c, e in regular_parameters(width):
        x = min(c, e)
        a, b = c+x, c+e-x
        histogram = (s, a, b, a, e, 2*c, e, a, b, a, s+c)
        ascending = tuple(j for j, count in enumerate(histogram) for _ in range(count))
        n = subtract_sorted(ascending)
        assert len(ascending) == width and sorted(digits(n)) == list(ascending)
        assert step(n) == n and n not in fixed
        fixed.add(n)
    return fixed


def histogram_census():
    total = 0
    points = []
    for width in range(1, 13):
        found = set()
        tested = 0
        for ascending in combinations_with_replacement(range(BASE), width):
            tested += 1
            n = subtract_sorted(ascending)
            if n and tuple(sorted(digits(n))) == ascending:
                found.add(n)
        assert tested == comb(width + 10, 10) and found == predicted(width)
        total += tested
        points.extend(sorted(found))
    literal = ["".join(DIGITS[d] for d in digits(n)) for n in points]
    print(f"Checked {total} histograms through width 12. Positive fixed points: {', '.join(literal)}.")


def output_census(limit):
    found = [set() for _ in range(limit + 1)]
    tested = 0
    for k in range(1, limit // 2 + 1):
        for ds in combinations_with_replacement(range(1, BASE), k):
            # From most significant to least, with z equal central places.
            high = ds[:0:-1] + (ds[0]-1,)
            if high[0] == 0:
                continue
            low = tuple(10-d for d in ds[:-1]) + (11-ds[-1],)
            n = value(high) * BASE**k
            units = value(low)
            extension = 10 * BASE**k
            for width in range(2*k, limit+1):
                tested += 1
                candidate = n + units
                if step(candidate) == candidate:
                    found[width].add(candidate)
                n = BASE*n + extension
    for width in range(1, limit+1):
        assert found[width] == predicted(width), (width, found[width], predicted(width))
    print(f"Checked {tested} candidate output words through width {limit} by ordinary subtraction. "
          f"Found {sum(map(len, found))} positive fixed points.")


def series_check(limit):
    coeff = [0] * (limit+1)
    # x^17 (1-x^13) / ((1-x^2)(1-x^4)(1-x^9)(1-x^15)).
    coeff[17] = 1
    coeff[30] = -1
    for period in (2, 4, 9, 15):
        for n in range(period, limit+1):
            coeff[n] += coeff[n-period]
    for n in range(1, limit+1):
        assert coeff[n] == sum(1 for _ in regular_parameters(n))
        coeff[n] += int(n == 2) + int(n >= 8 and n % 4 == 0) + int(n % 9 == 0)
    assert max(n for n in range(1, limit+1) if coeff[n] == 0) == 22
    print(f"Checked the generating-function coefficients at widths 1 through {limit}.")


def main():
    histogram_census()
    output_census(26)
    count = 0
    for width in range(1, 541):
        for word in special(width):
            n = value(word)
            assert digits(n) == word and len(word) == width and step(n) == n
            count += 1
    print(f"Checked {count} individual special witnesses through width 540.")
    series_check(180)


if __name__ == "__main__":
    main()
