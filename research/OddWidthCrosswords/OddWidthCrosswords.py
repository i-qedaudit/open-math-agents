"""Check the three-column classification against an independent search over horizontal rows."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, groupby, product


COLUMNS = tuple(((1 << length) - 1) << row for length in range(3, 7) for row in range(7 - length))
HISTOGRAMS = ((1, 2, 5, 6, 4, 2, 2), (2, 4, 6, 6, 6, 2, 2), (2, 4, 8, 8, 8, 4, 2))


@cache
def black_offsets(columns):
    return tuple(tuple(j for j, mask in enumerate(columns) if not (mask >> i) & 1) for i in range(6))


def overlaps(columns):
    return all(a & b for a, b in zip(columns, columns[1:]))


def reflect(columns):
    return tuple(int(f"{mask:06b}"[::-1], 2) for mask in reversed(columns))


def valid_band(columns):
    return overlaps(columns) and all(row and row[-1] - row[0] + 1 == len(row)
                                     for row in black_offsets(columns))


def valid_frame(columns):
    return overlaps(columns) and all(row == tuple(range(len(row))) for row in black_offsets(columns))


def precedes(x, y):
    return all(a[-1] <= b[0] for a, b in zip(black_offsets(x), black_offsets(y)))


def start(frame, band):
    return all(len(a) <= b[0] for a, b in zip(black_offsets(frame), black_offsets(band)))


FRAMES = tuple(f for f in product(COLUMNS, repeat=2) if valid_frame(f))
BANDS = tuple(x for x in product(COLUMNS, repeat=3) if valid_band(x))
CENTERS = tuple(x for x in BANDS if x == reflect(x))
EDGES = {x: tuple(y for y in BANDS if precedes(x, y)) for x in BANDS}
LIVE = tuple(x for x in BANDS if EDGES[x])
CORE = {x: (x[0], 63, x[-1]) for x in LIVE}


def check_graph():
    assert (len(FRAMES), len(BANDS), len(CENTERS), len(LIVE)) == (35, 16, 4, 6)
    assert sum(map(len, EDGES.values())) == 18
    for x in LIVE:
        center = CORE[x]
        assert set(EDGES[x]).intersection(LIVE) == {center}
        assert center == reflect(center) and center in EDGES[center]
        assert reflect(x) in EDGES[x] and reflect(x) in EDGES[center]
    print("35 frames, 16 bands and 18 joins. Every live band has exactly one live successor.")


def pictures(s):
    for frame in FRAMES:
        if s == 0:
            margins = black_offsets(frame)
            if all(len(a) + len(b) <= 2 for a, b in zip(margins, reversed(margins))):
                yield frame + (63,) + reflect(frame)
            continue
        for x in CENTERS if s == 1 else LIVE:
            if start(frame, x):
                bands = [x] if s == 1 else [x] + [CORE[x]] * (s - 2) + [reflect(x)]
                middle = tuple(mask for band in bands for mask in (*band, 63))
                yield frame + (63,) + middle + reflect(frame)


def pack(columns):
    return sum(1 << (i * len(columns) + j)
               for j, mask in enumerate(columns) for i in range(6) if (mask >> i) & 1)


def row_masks(s):
    """Distribute the two units of excess among the margins, runs and gaps of one row."""
    runs = s + 1
    masks = []
    for slack in combinations_with_replacement(range(2 * runs + 1), 2):
        extra = Counter(slack)
        pos = extra[0]
        row = 0
        for i in range(runs):
            length = 3 + extra[2 * i + 1]
            row |= ((1 << length) - 1) << pos
            pos += length
            if i + 1 < runs:
                pos += 1 + extra[2 * i + 2]
        assert pos + extra[2 * runs] == 4 * s + 5
        masks.append(row)
    return masks


def connected(picture, width):
    left = sum(1 << (i * width) for i in range(6))
    right = left << (width - 1)
    seen = picture & -picture
    while True:
        neighbors = (seen << width) | (seen >> width) | ((seen & ~right) << 1) | ((seen & ~left) >> 1)
        enlarged = seen | (neighbors & picture)
        if enlarged == seen:
            return seen == picture
        seen = enlarged


def row_search(s):
    """The first three rows are nested since an occupied column is a single run of length at least three."""
    width = 4 * s + 5
    rows = row_masks(s)
    supersets = {a: [b for b in rows if a & b == a] for a in rows}
    reverse = {a: int(f"{a:0{width}b}"[::-1], 2) for a in rows}
    # Each of the 64 columns can be tested independently from its actual white runs.
    legal = set()
    for mask in range(64):
        runs = [len(list(group)) for white, group in groupby((mask >> i) & 1 for i in range(6)) if white]
        if len(runs) == 1 and runs[0] >= 3:
            legal.add(mask)
    found = set()
    for top in rows:
        for second in supersets[top]:
            for third in supersets[second]:
                board = (top, second, third, reverse[third], reverse[second], reverse[top])
                if any(sum(((row >> j) & 1) << i for i, row in enumerate(board)) not in legal for j in range(width)):
                    continue
                picture = sum(row << (i * width) for i, row in enumerate(board))
                if connected(picture, width):
                    found.add(picture)
    return found


def main():
    check_graph()
    for s in range(22):
        width = 4 * s + 5
        models = [pack(columns) for columns in pictures(s)]
        assert len(models) == len(set(models))
        assert set(models) == row_search(s)
        counts = Counter(6 * width - model.bit_count() for model in models)
        assert counts == {6 * s + 2 * j: n for j, n in enumerate(HISTOGRAMS[min(s, 2)])}
        print(f"6 by {width}: identical sets of {len(models)} optimal grids, with all seven black counts.")


if __name__ == "__main__":
    main()
