#!/usr/bin/env python3
"""Independent integer subtraction and exhaustive checks of regular base-nine indices."""
from itertools import combinations


def digit_counts(n):
    counts = [0] * 9
    while n:
        n, digit = divmod(n, 9)
        counts[digit] += 1
    return tuple(counts)


def subtract_index(counts):
    ascending = "".join(str(d) * count for d, count in enumerate(counts))
    return int(ascending[::-1], 9) - int(ascending, 9)


def canonical(s, c):
    return (s,) + (2 * c,) * 7 + (s + c,)


def check():
    last_width = 24
    checked = 0
    found = set()
    for width in range(9, last_width + 1):
        for cuts in combinations(range(1, width), 8):
            if width - cuts[-1] <= cuts[0]:
                continue
            edges = (0,) + cuts + (width,)
            counts = tuple(b - a for a, b in zip(edges, edges[1:]))
            checked += 1
            candidate = subtract_index(counts)
            actual = digit_counts(candidate)
            if actual == counts:
                assert subtract_index(actual) == candidate
                found.add(counts)
    expected = {canonical(s, c)
                for c in range(1, last_width // 15 + 1)
                for s in range(1, (last_width - 15 * c) // 2 + 1)}
    assert found == expected
    print(f"Checked all {checked:,} regular histograms through {last_width} digits; found {len(found)} fixed points.")

    seen = set()
    for s in range(1, 13):
        for c in range(1, 13):
            counts = canonical(s, c)
            n = subtract_index(counts)
            assert sum(counts) == 2 * s + 15 * c
            middle = "".join(str(d) * c for d in range(7, 1, -1))
            word = "8" * s + middle + "1" * (c - 1) + "0" + "8" * c + middle + "1" * c + "0" * (s - 1) + "1"
            assert int(word, 9) == n
            assert digit_counts(n) == counts
            assert subtract_index(digit_counts(n)) == n
            seen.add(n)
    assert len(seen) == 144
    assert subtract_index(canonical(1, 1)) == int("87654320876543211", 9) == 16416600735609280
    print("Verified 144 parameter pairs by ordinary integer subtraction, including the 17-digit primitive proper point.")


if __name__ == "__main__":
    check()
