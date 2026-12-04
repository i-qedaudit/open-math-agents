"""Reproduce the line checks and the attaining grids for Ferland--Pratt 7.3.

No external packages are needed. A set bit represents a white cell.
"""

from itertools import groupby
from math import comb


def legal_lines(width):
    """Enumerate legal rows by extending each prefix with every allowed color."""
    def extend(index, trailing, bits):
        if index == width:
            if trailing == 0 or trailing >= 3:
                yield bits
            return
        if trailing == 0 or trailing >= 3:
            yield from extend(index + 1, 0, bits)
        yield from extend(index + 1, trailing + 1, bits | (1 << index))

    yield from extend(0, 0, 0)


def cells(bits, width):
    return [(bits >> index) & 1 for index in range(width)]


def run_lengths(line):
    return [sum(1 for _ in run) for white, run in groupby(line) if white]


def check_lines(m):
    n = 4 * m - 1
    domain = (1 << n) - 1
    special = sum(1 << j for j in range(3, n, 4))
    exterior = domain ^ special
    edges = 7 | (7 << (n - 3))
    edge_ends = 1 | (1 << (n - 1))
    seen = set()
    maximal = []
    tight = 0
    for white in legal_lines(n):
        assert white not in seen
        seen.add(white)
        lengths = run_lengths(cells(white, n))
        assert all(length >= 3 for length in lengths)
        runs = (white & ~(white << 1)).bit_count()
        black = domain ^ white
        assert runs == len(lengths) and runs <= m
        assert 3 * runs + black.bit_count() <= n
        assert 2 * runs <= (exterior & white).bit_count()
        if runs == m:
            maximal.append(white)
        if runs == m - 1 and black.bit_count() == m + 2 and not (black & special):
            assert white & edge_ends == 0
            assert (white & edges).bit_count() >= 2
            tight += 1

    # Count legal lines independently by assigning lengths to runs and gaps.
    # After their minimum lengths there are n-(4*k-1) free cells, distributed
    # over k runs, k-1 internal gaps and two exterior gaps.
    expected = 1 + sum(comb(n - 2 * k + 1, 2 * k) for k in range(1, m + 1))
    assert len(seen) == expected
    assert maximal == [exterior]
    assert tight == comb(m + 1, 2)
    print(f"Side {n}: {len(seen)} legal lines, one maximal line, {tight} tight separator rows.")


def attaining_grid(m):
    length = 4 * m - 5
    expanded = [0, 0, *range(length), length - 1, length - 1]
    phase = (1, 0, 2, 3)
    return [[c % 4 != phase[r % 4] for c in expanded] for r in expanded]


def check_constructions():
    examples = {15, 19, 23, 27, 31, 51, 199}
    for m in range(4, 51):
        n = 4 * m - 1
        board = attaining_grid(m)
        columns = list(zip(*board))
        assert len(board) == n and len(columns) == n
        score = 0
        for lines in (board, columns):
            counts = []
            for line in lines:
                lengths = run_lengths(line)
                assert len(line) == n and all(length >= 3 for length in lengths)
                counts.append(len(lengths))
            assert counts.count(m) == m + 1
            assert counts.count(m - 1) == n - m - 1
            score += sum(counts)
        assert 2 * score == n * n - 2 * n + 5
        if n in examples:
            print(f"Attaining grid at side {n}: {score} clues.")
    print("Verified each row and column of the attaining grids for all 4 <= m <= 50.")


if __name__ == "__main__":
    for parameter in range(4, 8):
        check_lines(parameter)
    check_constructions()
