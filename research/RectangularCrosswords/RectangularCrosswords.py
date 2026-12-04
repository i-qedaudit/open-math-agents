"""Independent checks for weak rectangular crossword grids with minimum word length k.

A set bit of a line represents a white cell. This script uses only the standard library.
"""

from itertools import groupby
from math import comb


def run_lengths(line):
    return [sum(1 for _ in run) for white, run in groupby(line) if white]


def legal_lines(k, n):
    def extend(index, trailing, bits):
        if index == n:
            if trailing == 0 or trailing >= k:
                yield bits
            return
        if trailing == 0 or trailing >= k:
            yield from extend(index + 1, 0, bits)
        yield from extend(index + 1, trailing + 1, bits | (1 << index))

    yield from extend(0, 0, 0)


def check_lines(k, t):
    n = (k + 1) * t + k
    domain = (1 << n) - 1
    separators = sum(1 << i for i in range(k, n, k + 1))
    ordinary = domain ^ separators
    end_segment = (1 << k) - 1
    boundary = end_segment | (end_segment << (n - k))
    tips = 1 | (1 << (n - 1))
    seen = set()
    maximal = []
    tight_count = 0
    for white in legal_lines(k, n):
        assert white not in seen
        seen.add(white)
        lengths = run_lengths((white >> i) & 1 for i in range(n))
        runs = len(lengths)
        assert all(length >= k for length in lengths)
        assert runs == (white & ~(white << 1)).bit_count()
        assert runs <= t + 1 and k * runs <= white.bit_count()
        assert (k - 1) * runs <= (ordinary & white).bit_count()
        if runs == t + 1:
            maximal.append(white)
        black = domain ^ white
        if runs == t and black.bit_count() == t + k and not (black & separators):
            assert not (white & tips)
            assert (white & boundary).bit_count() >= k - 1
            tight_count += 1

    # With j runs, distribute the cells left after j words and j-1 separators
    # among j run lengths, j-1 internal gaps, and the two boundary gaps.
    expected = 1 + sum(comb(n - (k - 1) * j + 1, 2 * j) for j in range(1, t + 2))
    assert len(seen) == expected and maximal == [ordinary]
    assert tight_count == comb(t + k - 1, k - 1)
    print(f"k={k}, side {n}: {expected} legal lines and {tight_count} tight separator lines.")


def make_grid(k, a, b):
    def expanded(t):
        length = (k + 1) * (t - 2) + 3
        return [0] * (k - 1) + list(range(length)) + [length - 1] * (k - 1)

    pi = [1, 0, *range(2, k + 1)]
    rows = expanded(a)
    columns = expanded(b)
    return [[j % (k + 1) != pi[i % (k + 1)] for j in columns] for i in rows]


def check_grid(k, a, b):
    board = make_grid(k, a, b)
    height = (k + 1) * a - 1
    width = (k + 1) * b - 1
    assert len(board) == height and all(len(row) == width for row in board)
    score = 0
    for direction, cap, expected_maximal in ((board, b, a + k - 2), (zip(*board), a, b + k - 2)):
        counts = []
        for line in direction:
            lengths = run_lengths(line)
            assert all(length >= k for length in lengths)
            counts.append(len(lengths))
        assert counts.count(cap) == expected_maximal
        assert all(count in (cap, cap - 1) for count in counts)
        score += sum(counts)
    assert 2 * (height + 1) * (width + 1) == (k + 1) * (score + height + width - 2*k + 4)
    return score


if __name__ == "__main__":
    for length, separators in ((2, 4), (2, 5), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5), (6, 3)):
        check_lines(length, separators)

    examples = ((2, 5, 7), (3, 4, 5), (4, 5, 6), (5, 6, 7))
    for length, a, b in examples:
        height = (length + 1) * a - 1
        width = (length + 1) * b - 1
        print(f"k={length}, {height} by {width}: {check_grid(length, a, b)} clues.")

    checked = 0
    for length in range(2, 11):
        minimum = max(length + 1, 5 if length == 2 else 0)
        for a, b in ((minimum, minimum), (minimum, minimum+3), (minimum+1, minimum),
                     (minimum+2, minimum+4), (minimum+3, minimum+6)):
            check_grid(length, a, b)
            checked += 1
    print(f"Checked all horizontal and vertical runs in {checked} constructions for k=2 through 10.")
