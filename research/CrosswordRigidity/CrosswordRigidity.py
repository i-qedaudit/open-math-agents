"""Independently construct the corner variants and enumerate saturated half-turn grids."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from pathlib import Path
from runpy import run_path


def corner_choices(height, width):
    northwest = ((), ((0, 0),), ((0, 0), (1, 0)), ((0, 3),))
    northeast = ((), ((0, width - 1),), ((0, width - 1), (0, width - 2)),
                 ((3, width - 1),))
    for left, right in product(northwest, northeast):
        top = (*left, *right)
        yield (*top, *((height - 1 - i, width - 1 - j) for i, j in top))


def variants(height, width, constructions):
    base = constructions["periodic_board"]((height - 2) // 4, (width - 2) // 4)
    for mirrored in (False, True):
        for additions in corner_choices(height, width):
            board = [row.copy() for row in base]
            for i, j in additions:
                assert board[i][j]
                board[i][j] = False
            yield tuple(tuple(reversed(row)) if mirrored else tuple(row) for row in board)


def pack(board):
    width = len(board[0])
    return sum(1 << (i * width + j) for i, row in enumerate(board)
               for j, white in enumerate(row) if white)


@cache
def saturated_lines(length):
    """Distribute three excess cells among margins, runs and separating blocks."""
    words = (length + 1) // 4
    assert length == 4 * words + 2
    masks = []
    for bins in combinations_with_replacement(range(2 * words + 1), 3):
        extra = Counter(bins)
        pos = extra[0]
        mask = 0
        for i in range(words):
            n = 3 + extra[2 * i + 1]
            mask |= ((1 << n) - 1) << pos
            pos += n
            if i + 1 < words:
                pos += 1 + extra[2 * i + 2]
        assert pos + extra[2 * words] == length
        masks.append(mask)
    assert len(masks) == len(set(masks))
    return masks


def enumerate_grids(height, width):
    """Search upper rows using both ends of every column. Test connectivity at each leaf."""
    rows = saturated_lines(width)
    half = height // 2
    prefix = [{0}] + [set() for _ in range(half)]
    for col in saturated_lines(height):
        key = 0
        for depth in range(half):
            bits = 2 * ((col >> depth) & 1) + ((col >> (height - 1 - depth)) & 1)
            key = 4 * key + bits
            prefix[depth + 1].add(key)

    def pair(row, j):
        return 2 * ((row >> j) & 1) + ((row >> (width - 1 - j)) & 1)

    pairs = width // 2
    row_by_pair = [[0] * 4 for _ in range(pairs)]
    row_digits = []
    reflected = []
    for idx, row in enumerate(rows):
        digits = [pair(row, j) for j in range(pairs)]
        row_digits.append(digits)
        for j, digit in enumerate(digits):
            row_by_pair[j][digit] |= 1 << idx
        reflected.append(int(f"{row:0{width}b}"[::-1], 2))
    compatible = [{(key, j): sum(row_by_pair[j][bit] for bit in range(4)
                                  if 4 * key + bit in prefix[depth + 1])
                   for key in prefix[depth] for j in range(pairs)} for depth in range(half)]
    left = sum(1 << (i * width) for i in range(height))
    right = left << (width - 1)
    found = set()

    def visit(depth, keys, whites):
        if depth == half:
            reached = whites & -whites
            while True:
                neighbors = ((reached << width) | (reached >> width)
                             | ((reached & ~right) << 1) | ((reached & ~left) >> 1))
                nxt = reached | (neighbors & whites)
                if nxt == reached:
                    if reached == whites:
                        found.add(whites)
                    return
                reached = nxt
        else:
            candidates = (1 << len(rows)) - 1
            for j, key in enumerate(keys):
                candidates &= compatible[depth][key, j]
            while candidates:
                bit = candidates & -candidates
                candidates ^= bit
                idx = bit.bit_length() - 1
                keys_next = [4 * key + digit for key, digit in zip(keys, row_digits[idx])]
                raised = ((rows[idx] << (width * depth))
                          | (reflected[idx] << (width * (height - 1 - depth))))
                visit(depth + 1, keys_next, whites | raised)

    visit(0, [0] * pairs, 0)
    return found


def main():
    sibling = Path(__file__).resolve().parents[1] / "FerlandRectangles" / "FerlandRectangles.py"
    constructions = run_path(sibling)
    for height, width in product((10, 14, 18, 22, 34, 50), repeat=2):
        boards = list(variants(height, width, constructions))
        packed = {pack(board) for board in boards}
        assert len(boards) == len(packed) == 32
        for board in boards:
            constructions["check_board"](board, (height - 2) // 4, (width - 2) // 4)
        minimum = (height * width - 36) // 4
        assert Counter(height * width - n.bit_count() - minimum for n in packed) == {
            0: 2, 2: 8, 4: 12, 6: 8, 8: 2}
        if (height, width) in ((10, 10), (10, 14), (14, 10), (14, 14), (14, 18), (18, 14), (18, 18), (22, 22)):
            assert enumerate_grids(height, width) == packed
            print(f"{height} by {width} matches the independently enumerated set of 32 grids.")
    print("1,152 explicit grids passed symmetry, connectedness, clue-length, score and black-count checks.")
    print("34 by 34 has 544 clues and black counts 280, 282, 284, 286 and 288 with multiplicities 2, 8, 12, 8 and 2.")


if __name__ == "__main__":
    main()
