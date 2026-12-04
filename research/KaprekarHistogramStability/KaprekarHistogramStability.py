"""Verify the first half-width at which the complete tail is polynomial."""

from collections import Counter
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "KaprekarHistogramLevels"))
from KaprekarHistogramLevels import digits, from_gaps, level, subtractions


def onset(base, size):
    if base < 2 or size < 1:
        raise ValueError("Use a base of at least two and a positive class size.")
    if base == 2:
        return 0
    if base == 3:
        return 2 if size <= 3 else 0
    if size == 1:
        return 1 if base == 7 else 2
    if base == 4:
        if size == 2:
            return 2
        if size == 3:
            return 1
        return size - 1
    return size if base == 10 else size + 1


def coefficients(samples):
    """Newton interpolation at consecutive integer arguments."""
    result = []
    row = list(samples)
    while row:
        result.append(row[0])
        row = [b - a for a, b in zip(row, row[1:])]
    return result


def evaluate(coeffs, offset):
    value, weight = 0, 1
    for j, c in enumerate(coeffs):
        value += weight * c
        weight = weight * (offset - j) // (j + 1)
    return value


def degree_bound(base, size):
    rank = (base + 1) // 2
    return rank if base < 4 or size == 1 else rank - 1


def compare(base, size, counts):
    start = max(2, size + 1)
    degree = degree_bound(base, size)
    assert len(counts) >= start + degree + 1
    coeffs = coefficients(counts[start:start + degree + 1])
    error = [evaluate(coeffs, m - start) - actual for m, actual in enumerate(counts)]
    last_bad = max((m for m, e in enumerate(error) if e), default=-1)
    assert last_bad + 1 == onset(base, size), (base, size, last_bad, error)
    if base >= 4:
        s = base // 2
        if size == 1:
            at_boundary = 1 if base % 2 == 0 else 3 - s
        else:
            at_boundary = (s - 2) * (s - 5) // 2 if base % 2 == 0 else 5 - 3 * s
        assert error[size] == at_boundary, (base, size, error[size])
        if base == 10 and size >= 3:
            assert error[size - 1] == (5 if size == 4 else -2)
    return len(error)


def main():
    profiles = formula_comparisons = 0
    for base in range(2, 28):
        for size in range(1, 43):
            stop = size + degree_bound(base, size) + 6
            counts = [level(base, m, size) for m in range(stop)]
            formula_comparisons += compare(base, size, counts)
            profiles += 1

    pairs = direct_inputs = enumerated_profiles = exact_counts = 0
    for base in range(2, 13):
        rows = []
        for m in range(21):
            if comb(m + base - 1, base - 1) > 50_000:
                break
            reference = None
            for width in (2 * m, 2 * m + 1):
                values = from_gaps(base, width)
                multisets = comb(width + base - 1, base - 1)
                if multisets <= 35_000:
                    assert values == subtractions(base, width)
                    direct_inputs += multisets
                for padded in (False, True):
                    histogram_sizes = Counter(digits(base, width, v, padded) for v in values)
                    frequencies = Counter(histogram_sizes.values())
                    if reference is None:
                        reference = frequencies
                    assert reference == frequencies, (base, width, padded)
                pairs += 1
            assert reference is not None
            for size in range(1, max(reference) + 3):
                assert level(base, m, size) == reference[size]
                exact_counts += 1
            rows.append(reference)
        for size in range(1, len(rows)):
            start = max(2, size + 1)
            if start + degree_bound(base, size) >= len(rows):
                continue
            compare(base, size, [row[size] for row in rows])
            enumerated_profiles += 1
    print(f"Interpolation of exact counts checked {profiles:,} base-size thresholds at "
          f"{formula_comparisons:,} half-widths.")
    print(f"Independent output enumeration checked {enumerated_profiles} thresholds and "
          f"{exact_counts:,} level counts across {pairs} base-width pairs.")
    print(f"Direct positional subtraction covered {direct_inputs:,} input digit multisets.")
    print("Checked both padding conventions and both width parities.")


if __name__ == "__main__":
    main()
