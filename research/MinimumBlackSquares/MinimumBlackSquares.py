"""Count black squares in clue-optimal American-style crossword grids."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, groupby
from pathlib import Path
import runpy


def reverse(mask, length):
    return int(f"{mask:0{length}b}"[::-1], 2)


def brute_lines(length):
    lines = []
    for mask in range(1 << length):
        runs = [sum(1 for _ in cells) for bit, cells in
                groupby((mask >> i) & 1 for i in range(length)) if bit]
        if len(runs) == (length + 1) // 4 and min(runs) >= 3:
            lines.append(mask)
    return lines


@cache
def saturated_lines(length):
    """Place the three spare cells in the two margins, word runs and gaps."""
    assert length >= 6 and length % 4 == 2
    words = (length + 1) // 4
    lines = []
    for extras in combinations_with_replacement(range(2 * words + 1), 3):
        sizes = [0] * (2 * words + 1)
        for position in extras:
            sizes[position] += 1
        cursor, mask = sizes[0], 0
        for word in range(words):
            letters = 3 + sizes[2 * word + 1]
            mask |= ((1 << letters) - 1) << cursor
            cursor += letters
            if word + 1 < words:
                cursor += 1 + sizes[2 * word + 2]
        assert cursor + sizes[-1] == length
        lines.append(mask)
    assert len(set(lines)) == len(lines)
    return lines


def spectrum(height, width):
    """Enumerate the top half of a board with column-prefix pruning."""
    assert min(height, width) >= 6 and height % 4 == width % 4 == 2
    rows = saturated_lines(width)
    columns = saturated_lines(height)
    half, pairs = height // 2, width // 2

    # An outermost pair of cells comes first in a column's two-bit encoding.
    prefixes = [{0}] + [set() for _ in range(half)]
    for col in columns:
        code = 0
        for i in range(half):
            pair = 2 * ((col >> i) & 1) + ((col >> (height - 1 - i)) & 1)
            code = 4 * code + pair
            prefixes[i + 1].add(code)

    # A top row fixes its half-turn partner. A column and its opposite are
    # reversals, so a single prefix constraint covers each opposing pair.
    row_pairs = [tuple(2 * ((row >> j) & 1) + ((row >> (width - 1 - j)) & 1)
                       for j in range(pairs)) for row in rows]
    masks = [[0] * 4 for _ in range(pairs)]
    for index, values in enumerate(row_pairs):
        for j, pair in enumerate(values):
            masks[j][pair] |= 1 << index
    allowed = []
    for depth in range(half):
        layer = {}
        for prefix in prefixes[depth]:
            for j in range(pairs):
                layer[prefix, j] = sum(masks[j][pair] for pair in range(4)
                                       if 4 * prefix + pair in prefixes[depth + 1])
        allowed.append(layer)

    left = sum(1 << (r * width) for r in range(height))
    right = left << (width - 1)
    reverse_rows = [reverse(mask, width) for mask in rows]
    histogram = Counter()

    def visit(depth, codes, whites):
        if depth == half:
            reached = whites & -whites
            while True:
                adjacent = ((reached << width) | (reached >> width)
                            | ((reached & ~right) << 1) | ((reached & ~left) >> 1))
                grown = reached | (adjacent & whites)
                if grown == reached:
                    break
                reached = grown
            if reached == whites:
                histogram[height * width - whites.bit_count()] += 1
            return
        candidates = (1 << len(rows)) - 1
        for j, code in enumerate(codes):
            candidates &= allowed[depth][code, j]
        while candidates:
            choice = candidates & -candidates
            candidates ^= choice
            index = choice.bit_length() - 1
            new_codes = tuple(4 * code + pair for code, pair in zip(codes, row_pairs[index]))
            added = ((rows[index] << (depth * width))
                     | (reverse_rows[index] << ((height - 1 - depth) * width)))
            visit(depth + 1, new_codes, whites | added)

    visit(0, (0,) * pairs, 0)
    return histogram


def main():
    sibling = Path(__file__).resolve().parent.parent / "FerlandRectangles" / "FerlandRectangles.py"
    constructions = runpy.run_path(sibling)
    for a in range(1, 20):
        for b in range(1, 20):
            if a == 1:
                board = constructions["six_row_board"](b)
            elif b == 1:
                board = list(zip(*constructions["six_row_board"](a)))
            else:
                board = constructions["periodic_board"](a, b)
            constructions["check_board"](board, a, b)
            height, width = len(board), len(board[0])
            black = sum(not white for row in board for white in row)
            assert 4 * black + 36 == height * width
    print("361 explicit optimal grids attain the black-square lower bound.")
    for length in (6, 10, 14):
        assert sorted(saturated_lines(length)) == brute_lines(length)
    outputs = {}
    for height, width in ((6, 6), (6, 10), (10, 6), (6, 14), (10, 10), (10, 14),
                          (14, 14), (14, 18), (18, 18), (22, 22)):
        counts = spectrum(height, width)
        assert 4 * min(counts) + 36 == height * width
        outputs[height, width] = counts
        print(f"{height} by {width}, black squares and number of maximizing boards: "
              + ", ".join(f"{b} ({n})" for b, n in sorted(counts.items())))
    assert outputs[6, 10] == outputs[10, 6]
    assert sum(outputs[6, 6].values()) == 48 and sum(outputs[6, 10].values()) == 94


if __name__ == "__main__":
    main()
