"""Count maximal white runs, check the three rules, and enumerate small symmetric boards."""

from collections import deque
from itertools import groupby, product


def runs(line):
    return [sum(1 for _ in cells) for white, cells in groupby(line) if white]


def connected(board):
    height, width = len(board), len(board[0])
    whites = {(r, c) for r in range(height) for c in range(width) if board[r][c]}
    if not whites:
        return True
    reached = {min(whites)}
    queue = deque(reached)
    while queue:
        r, c = queue.popleft()
        for cell in ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)):
            if cell in whites and cell not in reached:
                reached.add(cell)
                queue.append(cell)
    return len(reached) == len(whites)


def periodic_board(a, b):
    def coordinates(t):
        length = 4 * (t - 1) + 2
        return [0, 0, *range(length), length - 1, length - 1]

    permutation = (2, 3, 1, 0)
    return [[c % 4 != permutation[r % 4] for c in coordinates(b)] for r in coordinates(a)]


def six_row_board(b):
    width = 4 * b + 2
    black = {4 * i + int(2 * i > b) for i in range(1, b)}
    top = [col not in black for col in range(1, width + 1)]
    return [top] * 3 + [top[::-1]] * 3


def check_board(board, a, b):
    height, width = 4 * a + 2, 4 * b + 2
    assert len(board) == height and all(len(row) == width for row in board)
    assert all(tuple(row) == tuple(opposite[::-1]) for row, opposite in zip(board, reversed(board)))
    assert connected(board)
    totals = []
    for lines, expected in ((board, b), (zip(*board), a)):
        total = 0
        for line in lines:
            lengths = runs(line)
            assert len(lengths) == expected and min(lengths) >= 3
            total += len(lengths)
        totals.append(total)
    assert 2 * sum(totals) == height * width - height - width
    return tuple(totals)


def legal_masks(length):
    counts = {}
    for bits in range(1 << length):
        lengths = runs((bits >> i) & 1 for i in range(length))
        if all(n >= 3 for n in lengths):
            counts[bits] = len(lengths)
    return counts


def exact_small(height, width):
    """Enumerate every choice of the top half, which uniquely determines a half-turn board."""
    assert height % 2 == 0
    row_counts = legal_masks(width)
    col_counts = legal_masks(height)
    reversed_row = {row: int(f"{row:0{width}b}"[::-1], 2) for row in row_counts}
    # A full column consists of the top half and the reversed top half of its opposite.
    half = height // 2
    pair_score = {}
    for left, right in product(range(1 << half), repeat=2):
        reflected = int(f"{right:0{half}b}"[::-1], 2)
        pair_score[left, right] = col_counts.get(left | (reflected << half))
    best, multiplicity = -1, 0
    for top in product(row_counts, repeat=half):
        columns = [sum(((row >> col) & 1) << r for r, row in enumerate(top)) for col in range(width)]
        counts = [pair_score[col, opposite] for col, opposite in zip(columns, reversed(columns))]
        if None in counts:
            continue
        total = 2 * sum(row_counts[row] for row in top) + sum(counts)
        if total < best:
            continue
        full = (*top, *(reversed_row[row] for row in reversed(top)))
        board = [[(row >> j) & 1 for j in range(width)] for row in full]
        if connected(board):
            if total > best:
                best, multiplicity = total, 0
            multiplicity += 1
    return best, multiplicity


if __name__ == "__main__":
    for a in range(2, 27):
        for b in range(2, 27):
            check_board(periodic_board(a, b), a, b)
    print("625 periodic boards passed symmetry, connectivity, minimum length and exact line counts.")

    for b in range(1, 191):
        board = six_row_board(b)
        check_board(board, 1, b)
        check_board(list(zip(*board)), b, 1)
    print("190 six-row boards and their transposes passed the same checks.")

    for a, b in ((1, 2), (2, 3), (3, 5), (5, 9)):
        height, width = 4 * a + 2, 4 * b + 2
        board = six_row_board(b) if a == 1 else periodic_board(a, b)
        across, down = check_board(board, a, b)
        print(f"{height} by {width}: {across} Across, {down} Down, {across + down} total.")

    for height, width in ((6, 6), (6, 10), (10, 6)):
        best, multiplicity = exact_small(height, width)
        assert 2 * best == height * width - height - width
        print(f"Full enumeration at {height} by {width}: maximum {best}, attained by {multiplicity} boards.")
