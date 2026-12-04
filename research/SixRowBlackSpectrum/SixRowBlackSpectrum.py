"""Reproduce the six-row transfer and compare its actual pictures with an independent row search."""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from runpy import run_path


COLUMNS = tuple(((1 << length) - 1) << start
                for length in range(3, 7) for start in range(7 - length))
HISTOGRAMS = (
    (1, 2, 5, 10, 10, 8, 6, 4, 2),
    (2, 4, 10, 16, 18, 18, 14, 8, 4),
    (2, 8, 20, 32, 38, 34, 24, 10, 4),
    (2, 8, 20, 32, 40, 36, 26, 12, 4),
)


@cache
def turn(mask):
    return int(f"{mask:06b}"[::-1], 2)


@cache
def reflect(columns):
    return tuple(turn(mask) for mask in reversed(columns))


@cache
def black_offsets(columns):
    return tuple(tuple(j for j, mask in enumerate(columns) if not (mask >> i) & 1)
                 for i in range(6))


@cache
def ink(columns):
    return sum(6 - mask.bit_count() for mask in columns)


def joined(columns):
    return all(a & b for a, b in zip(columns, columns[1:]))


def band_ok(columns):
    return joined(columns) and all(row and row[-1] - row[0] + 1 == len(row)
                                   for row in black_offsets(columns))


def frame_ok(columns):
    return joined(columns) and all(row == tuple(range(len(row))) for row in black_offsets(columns))


def follows(left, right):
    return left[-1] & right[0] and all(a[-1] <= b[0] for a, b in
                                      zip(black_offsets(left), black_offsets(right)))


def starts(frame, band):
    return frame[-1] & band[0] and all(len(a) <= b[0] for a, b in
                                      zip(black_offsets(frame), black_offsets(band)))


def empty_middle(frame):
    offsets = black_offsets(frame)
    return bool(frame[-1] & turn(frame[-1])) and all(
        len(a) + len(b) <= 3 for a, b in zip(offsets, reversed(offsets)))


FRAMES = tuple(f for f in product(COLUMNS, repeat=3) if frame_ok(f))
BANDS = tuple(b for b in product(COLUMNS, repeat=4) if band_ok(b))
CENTERS = tuple(b for b in BANDS if b == reflect(b))
EDGES = {x: tuple(y for y in BANDS if follows(x, y)) for x in BANDS}
FIRST = {f: tuple(x for x in BANDS if starts(f, x)) for f in FRAMES}


def terminal(odd):
    if odd:
        return {x: Counter((ink(y) - 6) // 2 for y in CENTERS if follows(x, y)) for x in BANDS}
    return {x: Counter({0: 1}) if follows(x, reflect(x)) else Counter() for x in BANDS}


def advance(vector):
    result = {x: Counter() for x in BANDS}
    for x, successors in EDGES.items():
        for y in successors:
            for exponent, count in vector[y].items():
                result[x][exponent + ink(y) - 6] += count
    return result


def read(vector):
    result = Counter()
    for frame, choices in FIRST.items():
        for x in choices:
            for exponent, count in vector[x].items():
                result[exponent + ink(frame) + ink(x) - 6] += count
    return result


def check_transfer():
    assert (len(COLUMNS), len(FRAMES), len(BANDS), len(CENTERS)) == (10, 84, 190, 10)
    assert sum(map(len, EDGES.values())) == 1052
    assert all(ink(c) >= 6 and ink(c) % 2 == 0 for c in CENTERS)
    zero = Counter(ink(f) for f in FRAMES if empty_middle(f))
    one = Counter(ink(f) + (ink(y) - 6) // 2 for f, y in product(FRAMES, CENTERS) if starts(f, y))
    even, odd = terminal(False), terminal(True)
    stable = advance(even)
    assert advance(odd) == stable and advance(stable) == stable
    polynomial = Counter({0: 1, 1: 2, 2: 2})
    assert [v for v in stable.values() if v] == [polynomial] * 6
    values = [zero, one, read(even), read(odd)]
    assert read(stable) == values[-1]
    for histogram, expected in zip(values, HISTOGRAMS):
        assert histogram == Counter(dict(enumerate(expected)))
    print("84 frames, 190 bands, 10 central bands and 1,052 directed joins.")
    print("Both parities reach the same fixed vector after one step. Its six nonzero entries are 1 + 2z + 2z².")


@cache
def interior(odd, depth, x):
    """List the full column sequences between x and its forced reflected partner."""
    if depth == 0:
        if odd:
            return tuple(y for y in CENTERS if follows(x, y))
        return ((),) if follows(x, reflect(x)) else ()
    return tuple(y + inside + reflect(y) for y in EDGES[x]
                 for inside in interior(odd, depth - 1, y))


def drawings(s):
    for frame in FRAMES:
        other = reflect(frame)
        if s == 0:
            if empty_middle(frame):
                yield frame + other
        elif s == 1:
            for y in CENTERS:
                if starts(frame, y):
                    yield frame + y + other
        else:
            for x in FIRST[frame]:
                for inside in interior(s % 2, (s - 2) // 2, x):
                    yield frame + x + inside + reflect(x) + other


def row_major(columns):
    width = len(columns)
    return sum(1 << (i * width + j) for j, mask in enumerate(columns)
               for i in range(6) if (mask >> i) & 1)


def main():
    check_transfer()
    sibling = Path(__file__).resolve().parent.parent / "CrosswordRigidity" / "CrosswordRigidity.py"
    enumerate_rows = run_path(str(sibling))["enumerate_grids"]
    for s in range(18):
        width = 4 * s + 6
        boards = [row_major(cols) for cols in drawings(s)]
        assert len(boards) == len(set(boards))
        assert set(boards) == enumerate_rows(6, width)
        counts = Counter(6 * width - whites.bit_count() for whites in boards)
        expected = {6 * s + 2 * j: n for j, n in enumerate(HISTOGRAMS[min(s, 3)])}
        assert counts == expected
        print(f"6 by {width}: both searches found the same {len(boards)} pictures and all nine black-square counts.")


if __name__ == "__main__":
    main()
