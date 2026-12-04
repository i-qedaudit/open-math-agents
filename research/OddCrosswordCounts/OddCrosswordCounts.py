"""Independent finite checks for odd square grids with minimum answer length m.

Run with Python 3.10 or newer. A row is a bit mask with a 1 for each white cell.
The domain search uses only the crossword rules, symmetry, and finite propagation.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def count_formula(m):
    if m < 2:
        raise ValueError("the formula applies to m >= 2")
    t = m // 2
    return (4 * (m + 1) * comb(2 * m, m) - 4 * comb(m + t + 1, m + 1)
            + 2 * comb(2 * t, t) + 3 * (m - t) ** 2 - 4)


def good_line(mask, n, m):
    if mask == 0:
        return False
    length = 0
    for i in range(n + 1):
        if (mask >> i) & 1:
            length += 1
        else:
            if 0 < length < m:
                return False
            length = 0
    return True


def reverse(mask, n):
    return sum(((mask >> i) & 1) << (n - i - 1) for i in range(n))


def connected(rows, n):
    board = sum(row << (n * i) for i, row in enumerate(rows))
    left = sum(1 << (n * i) for i in range(n))
    right = left << (n - 1)
    reached = board & -board
    while True:
        neighbors = ((reached << n) | (reached >> n) |
                     ((reached & ~left) >> 1) | ((reached & ~right) << 1))
        updated = reached | (neighbors & board)
        if updated == reached:
            return reached != 0 and reached == board
        reached = updated


def valid(rows, m):
    n = len(rows)
    columns = [sum(((row >> j) & 1) << i for i, row in enumerate(rows))
               for j in range(n)]
    return (all(good_line(line, n, m) for line in (*rows, *columns))
            and all(rows[n - 1 - i] == reverse(row, n) for i, row in enumerate(rows))
            and connected(rows, n))


def count_by_rows(m):
    n = 2 * m + 1
    words = [mask for mask in range(1, 1 << n) if good_line(mask, n, m)]
    reversals = {row: reverse(row, n) for row in words}
    symmetric = [row for row in words if row == reversals[row]]
    domain = (1 << len(words)) - 1
    symmetric_domain = sum(1 << i for i, word in enumerate(words) if word in symmetric)
    # Compatible vertical words for each top/bottom bit pair.
    masks = []
    for i in range(m + 1):
        choices = [0] * 4
        for index, word in enumerate(words):
            pair = ((word >> i) & 1) + 2 * ((word >> (n - 1 - i)) & 1)
            choices[pair] |= 1 << index
        masks.append(choices)
    pairs = {row: [((row >> j) & 1) + 2 * ((reversals[row] >> j) & 1)
                   for j in range(m + 1)] for row in words}

    def visit(top, domains):
        i = len(top)
        total = 0
        for row in symmetric if i == m else words:
            next_domains = []
            for current, pair in zip(domains, pairs[row]):
                remaining = current & masks[i][pair]
                if not remaining:
                    break
                next_domains.append(remaining)
            else:
                if i == m:
                    rows = [*top, row, *(reversals[v] for v in reversed(top))]
                    total += connected(rows, n)
                else:
                    total += visit([*top, row], next_domains)
        return total

    return visit([], [domain] * m + [symmetric_domain])


def symmetric_five():
    """Test all 2^13 colorings, independent of row-domain propagation."""
    n = 5
    boards = []
    for seed in range(1 << 13):
        bits = [(seed >> min(i, 24 - i)) & 1 for i in range(25)]
        rows = tuple(sum(bits[5 * i + j] << j for j in range(5)) for i in range(5))
        if valid(rows, 2):
            boards.append(rows)
    assert len(boards) == len(set(boards)) == 59
    classes = Counter((int(not (g[0] & 1)) + int(not (g[0] & 16)), (g[2] >> 2) & 1)
                      for g in boards)
    assert classes == {(0, 0): 1, (0, 1): 4, (1, 0): 8, (1, 1): 26, (2, 0): 9, (2, 1): 11}
    exceptional = {g for g in boards if not (g[0] & 17) and g[2] & 4
                   and not valid((*g[:2], g[2] ^ 4, *g[3:]), 2)}
    assert exceptional == {(12, 28, 31, 7, 6), (6, 7, 31, 28, 12)}
    return classes


def stratum(m, center, u, v):
    if u == v == 0:
        s = comb(2 * m, m) + 2 * m * comb(2 * m, m + 1)
        return s if center else s - 4
    if u == 0 or v == 0:
        a = max(u, v)
        return 2 * comb(2 * m - a, m) + 2 * a - 1
    return 1 + 2 * comb(2 * m - u - v, m - u)


def strata(m):
    k = (m + 1) // 2
    cases = [(0, 0, 0)] + [(1, u, v) for u in range(k + 1) for v in range(k + 1)]
    return {case: stratum(m, *case) for case in cases}


def by_diagrams(m):
    """Reconstruct each diagram pair and test each board directly."""
    n = 2 * m + 1
    shapes = [tuple(reversed(rows)) for rows in combinations_with_replacement(range(m + 1), m)]
    counts = Counter()
    strata_keys = tuple(strata(m))
    for a, b in product(shapes, repeat=2):
        if a[-1] + b[-1] < m - 1 or a.count(m) + b.count(m) < m - 1:
            continue
        for (h, u, v) in strata_keys:
            rows = []
            for i in range(-m, m + 1):
                if i == 0:
                    row = sum(1 << (m + j) for j in range(-m + v, m - v + 1))
                    if not h:
                        row ^= 1 << m
                else:
                    left, right = (a, b) if i < 0 else (b, a)
                    l, r = left[abs(i) - 1], right[abs(i) - 1]
                    row = (((1 << (1 + l + r)) - 1) << (m - l))
                    if abs(i) > m - u:
                        row ^= 1 << m
                rows.append(row)
            if valid(rows, m):
                counts[h, u, v] += 1
    return counts


if __name__ == "__main__":
    symmetric_five()
    print("All 8192 symmetric 5 by 5 grids checked; 59 pass, with two center-essential grids in the four-black-corner class.")
    for size in (2, 3, 4):
        assert by_diagrams(size) == strata(size)
    for size in range(2, 61):
        assert sum(strata(size).values()) == count_formula(size)
    for size in range(2, 9):
        n = 2 * size + 1
        count = count_by_rows(size)
        assert count == count_formula(size)
        print(f"All legal {n} by {n} grids, row-domain search: {count}")
    print("Every diagram stratum agrees for m = 2, 3, 4; the closed expression agrees with the stratum sum through m = 60.")
