"""Reproduce the small-class-number bounds used for OEIS A095812."""

import argparse
import hashlib
import json
from math import gcd, isqrt
from pathlib import Path


CHECKSUM = "87cbc9f50edd5192a820bcffd381e274b0b4e6cb3955e6637a0abaaf22eafa3c"


def reduced_form_count(discriminant):
    """Count primitive reduced forms of negative discriminant -discriminant."""
    count = 0
    for a in range(1, isqrt(discriminant // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(discriminant + b*b, 4*a)
            if remainder or c < a or (b < 0 and (-b == a or c == a)):
                continue
            if gcd(a, gcd(abs(b), c)) == 1:
                count += 1
    return count


def square_orbits(n):
    """Count all sorted positive triples, primitive positive permutations and primitive binary pairs."""
    count = weight = binary = 0
    for x in range(1, isqrt(n // 2) + 1):
        y = isqrt(n - x*x)
        binary += x <= y and x*x + y*y == n and gcd(x, y) == 1
    for x in range(1, isqrt(n // 3) + 1):
        for y in range(x, isqrt((n - x*x)//2) + 1):
            residual = n - x*x - y*y
            z = isqrt(residual)
            if z*z == residual:
                count += 1
                if gcd(x, gcd(y, z)) == 1:
                    weight += 1 if x == z else (3 if x == y or y == z else 6)
    return count, weight, binary


def check_table(path):
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    if digest != CHECKSUM:
        raise ValueError("The table differs from the published file at commit 1cbb56fc")
    counts = [0, 0]
    maxima = [(0, 0, 0), (0, 0, 0)]
    total = 0
    with path.open(encoding="ascii") as stream:
        for row, line in enumerate(stream, start=1):
            label, entries = line.split(":", 1)
            h = int(label)
            if h != row:
                raise ValueError(f"Unexpected class number on line {row}")
            discriminants = json.loads(entries)
            total += len(discriminants)
            if h > 272:
                continue
            for d in discriminants:
                if d % 8 == 3 and h <= 68:
                    category, n = 0, d
                elif d % 4 == 0 and (d//4) % 4 in (1, 2):
                    category, n = 1, d//4
                else:
                    continue
                counts[category] += 1
                maxima[category] = max(maxima[category], (n, h, d))
    if (row, total) != (1000, 6450424):
        raise ValueError("Published table dimensions disagree")
    if counts != [15176, 107607] or maxima != [(991027, 63, 991027), (1809322, 270, 7237288)]:
        raise ValueError(f"Unexpected subsets {counts=} {maxima=}")
    for category, (count, (n, h, d)) in enumerate(zip(counts, maxima)):
        got_h = reduced_form_count(d)
        triples, weight, pairs = square_orbits(n)
        if got_h != h:
            raise ValueError(f"Reduced forms give {got_h} for -{d}; expected {h}")
        if category == 0:
            assert 3*h == weight and pairs == 0 and triples == 32
        else:
            assert 3*h == 2*weight + 6*pairs and triples == 67
        print(f"{count} orders; largest n = {n}; h(-{d}) = {h}; "
              f"r = {triples}, W = {weight}, B = {pairs}")
    print(f"Checked {total} table entries, SHA-256 {digest}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="path to Cremona and Sutherland's cmdiscs1000.txt")
    check_table(parser.parse_args().table)
