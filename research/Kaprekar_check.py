"""Recheck the digit identities, concrete orbits and optional cone-verifier output."""

import argparse
from collections import Counter
from itertools import combinations_with_replacement
import json
from pathlib import Path
from random import Random


def histogram(word, base):
    counts = Counter(word)
    return tuple(counts[i] for i in range(base))


def subtract_digits(word, base):
    low = sorted(word)
    borrow = 0
    result = []
    for x, y in zip(low, reversed(low)):
        difference = x - y - borrow
        result.append(difference % base)
        borrow = int(difference < 0)
    assert borrow == 0
    return tuple(reversed(result))


def folded_profile(h):
    width = sum(h)
    cuts = []
    prefix = 0
    for count in h[:-1]:
        prefix += count
        cuts.append(min(prefix, width - prefix))
    cuts.sort()
    lengths = [b - a for a, b in zip([0] + cuts, cuts)]
    return tuple(reversed(lengths)), width - 2 * cuts[-1]


def profile_image(m, center):
    base = len(m) + 1
    used = [i + 1 for i, v in enumerate(m) if v]
    if not used:
        return (center,) + (0,) * (base - 1)
    lo, hi = used[0], used[-1]
    h = [0] * base
    for d, count in enumerate(m, 1):
        h[d] += count
        h[base - 1 - d] += count
    h[-1] += center
    h[lo] -= 1
    h[lo - 1] += 1
    h[base - 1 - hi] -= 1
    h[base - hi] += 1
    return tuple(h)


def check_digits(word, base):
    m, center = folded_profile(histogram(word, base))
    ordered = sorted(word)
    pairs = Counter(y - x for x, y in zip(ordered[: len(word) // 2], reversed(ordered)))
    assert m == tuple(pairs[i] for i in range(1, base))
    out = subtract_digits(word, base)
    assert profile_image(m, center) == histogram(out, base)
    if any(m):
        assert (out[0] == 0) == (sum(m) == 1 and m[0] == 1)


def orbit(word):
    seen = []
    while word not in seen:
        seen.append(word)
        word = subtract_digits(word, 10)
        assert word[0] > 0
    assert word == seen[0]
    return seen


def decimal(text):
    return tuple(map(int, str(text)))


def verify_orbits():
    for period, first in (
        (2, 53955),
        (3, 64308654),
        (4, 61974),
        (4, 62964),
        (5, 86420987532),
        (8, 7509843),
        (8, 76320987633),
        (14, 753098643),
    ):
        w = decimal(first)
        cycle = orbit(w)
        assert len(cycle) == period and min(cycle) == w
    templates = [
        ("4", "2087", "6"),
        ("85", "17", "42"),
        ("75", "08", "43"),
        ("84", "08", "52"),
        ("86", "08", "32"),
        ("86", "26", "32"),
        ("64", "26", "54"),
    ]
    for t in (0, 1, 2, 3, 8, 37, 91):
        cycle = [
            decimal(left + "3" * t + middle + "6" * t + right)
            for left, middle, right in templates
        ]
        assert orbit(cycle[0]) == cycle and min(cycle) == cycle[0]


def check_minima():
    # Every point on a cycle is an image. Enumerating the sorted input
    # multisets suffices because Kaprekar subtraction factors through them.
    def image_value(word):
        value = 0
        for digit in subtract_digits(word, 10):
            value = 10 * value + digit
        return value

    images = set()
    for width in range(1, 12):
        for word in combinations_with_replacement(range(10), width):
            images.add(image_value(word))
    unvisited = set(images)
    minima = {}
    while unvisited:
        x = next(iter(unvisited))
        positions = {}
        path = []
        while x in unvisited:
            unvisited.remove(x)
            positions[x] = len(path)
            path.append(x)
            x = image_value(decimal(x))
            assert x in images
        if x in positions:
            cycle = path[positions[x] :]
            period = len(cycle)
            least = min(cycle)
            minima[period] = min(least, minima.get(period, least))
    assert minima == {
        1: 0,
        2: 53955,
        3: 64308654,
        4: 61974,
        5: 86420987532,
        7: 420876,
        8: 7509843,
        14: 753098643,
    }
    print(
        "Verified all positive-period minima in the table through eleven decimal digits."
    )


def verify_regions(paths):
    data = {}
    for path in paths:
        for line in path.read_text().splitlines():
            row = json.loads(line)
            key = (row["period"], tuple(row["extremes"]), row["middle"])
            assert key not in data
            data[key] = row
    expected_nodes = {
        4: 10511,
        6: 31827,
        7: 45060,
        8: 59308,
        9: 74367,
        10: 90178,
        11: 106939,
        12: 124054,
        13: 142232,
        14: 160757,
    }
    expected = {
        (4, 2, 6): [(0, 0, 1, 1, 0, 1)],
        (4, 2, 7): [(0, 0, 2, 0, 0, 1)],
        (7, 1, 4): [(0, 1, 1, 0, 1, 0), (0, 1, 1, 1, 1, 0)],
        (8, 1, 7): [(0, 1, 1, 0, 1, 1), (0, 1, 2, 2, 0, 1)],
        (14, 1, 7): [(0, 1, 1, 1, 1, 1), (0, 1, 2, 1, 0, 1)],
    }
    for p in sorted({key[0] for key in data}):
        cases = [row for (period, _, _), row in data.items() if period == p]
        assert (
            len(cases) == 53
            and sum(sum(row["nodes"]) for row in cases) == expected_nodes[p]
        )
        for row in cases:
            lo, hi = row["extremes"]
            cells = row["primitive_cells"]
            predicted = (
                expected.get((p, lo, hi), []) if row["middle"] == "const" else []
            )
            assert len(cells) == len(predicted)
            assert sorted(tuple(c["integer_witness"]) for c in cells) == sorted(
                predicted
            )
            for c in cells:
                s = tuple(c["integer_witness"])
                assert c["vertices"] == [[1, *s]]
                ray = [[0, 0, 0, 1, 0, 0]] if p == 7 and s[3] == 1 else []
                assert c["directions"] == ray
                h = list(s[:5]) + list(s[:5][::-1])
                h[-1] += s[5]
                for d, n in ((lo, -1), (lo - 1, 1), (9 - hi, -1), (10 - hi, 1)):
                    h[d] += n
                word = tuple(d for d, count in enumerate(h) for _ in range(count))
                members = orbit(subtract_digits(word, 10))
                assert len(members) == p
                least = int("".join(map(str, min(members))))
                targets = {
                    4: (61974, 62964),
                    7: (420876, 43208766),
                    8: (7509843, 76320987633),
                    14: (753098643,),
                }
                assert least in targets[p]
    print("Verified the exhaustive region tables for", sorted({k[0] for k in data}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "regions", type=Path, nargs="*", help="JSON lines from the cone backend"
    )
    args = parser.parse_args()
    checks = 0
    for base in range(2, 11):
        for width in range(1, 8):
            for word in combinations_with_replacement(range(base), width):
                check_digits(word, base)
                checks += 1
    rng = Random(151959)
    for _ in range(3000):
        base = rng.randrange(2, 30)
        word = [rng.randrange(base) for _ in range(rng.randrange(1, 230))]
        check_digits(word, base)
        checks += 1
    verify_orbits()
    check_minima()
    print(
        "Verified",
        checks,
        "digit multisets, the isolated representatives and seven cycle templates.",
    )
    if args.regions:
        verify_regions(args.regions)
