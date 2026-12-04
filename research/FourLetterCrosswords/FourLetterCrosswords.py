"""Independent finite checks for the extremal four-letter crossword theorem."""
from collections import deque
from functools import lru_cache
from itertools import groupby
from hashlib import sha256


def length_profile(line):
    return [sum(1 for _ in run) for white, run in groupby(line) if white]


def grid(m):
    # Tile the shorter square, then repeat its first and last rows and columns.
    labels = [0]*3 + list(range(5*m-6)) + [5*m-7]*3
    return [bytearray((col-2*row-1) % 5 != 0 for col in labels) for row in labels]


def check_board(m):
    board = grid(m)
    n = 5*m
    assert len(board) == n and all(len(row) == n for row in board)
    assert board == [row[::-1] for row in reversed(board)]
    assert board[0][0]
    visited = {0}
    queue = deque([0])
    while queue:
        i, j = divmod(queue.popleft(), n)
        for r, c in ((i-1, j), (i+1, j), (i, j-1), (i, j+1)):
            point = r*n+c
            if 0 <= r < n and 0 <= c < n and board[r][c] and point not in visited:
                visited.add(point)
                queue.append(point)
    assert len(visited) == sum(map(sum, board))
    counts = []
    for lines in (board, zip(*board)):
        profile = [length_profile(line) for line in lines]
        assert all(length >= 4 for row in profile for length in row)
        assert sum(len(words) == m for words in profile) == 2*m+4
        assert all(len(words) in (m-1, m) for words in profile)
        counts.append(sum(map(len, profile)))
    assert counts[0] == counts[1] and sum(counts) == 10*m*m - 6*m + 8
    return sum(counts)


def check_lines():
    total = 0
    for m in (2, 3, 4):
        n = 5*m
        middle = sum(1 << i for i in range(n) if i % 5 in (1, 2, 3))
        trim = middle ^ (1 << 1) ^ (1 << (n-2))
        for word in range(1 << n):
            starts = word & ~(word << 1)
            required = starts | (starts << 1) | (starts << 2) | (starts << 3)
            if required & ~word:
                continue
            total += 1
            deficit = m - starts.bit_count()
            assert deficit >= 0
            assert (trim & ~word).bit_count() <= m*deficit
            if deficit == 0:
                assert not middle & ~word
                for j in range(m-1):
                    assert ((word >> (5*j+4)) & 3) != 3
    print(f"Checked all binary lines of lengths 10, 15 and 20; {total} satisfy the length rule.")


def independent_optimum_10():
    """Rule out 37 clues by exact row/column constraint search, ignoring symmetry and connectivity."""
    n = 10
    goal = 37
    words, scores = [], []
    for word in range(1 << n):
        profile = length_profile((word >> j) & 1 for j in range(n))
        if all(length >= 4 for length in profile):
            words.append(word)
            scores.append(len(profile))
    all_words = (1 << len(words)) - 1
    ones = [sum(1 << h for h, w in enumerate(words) if w & (1 << j)) for j in range(n)]
    zeros = [all_words ^ mask for mask in ones]
    at_least = [sum(1 << h for h, c in enumerate(scores) if c >= bound) for bound in range(3)]
    assert len(words) == 34 and max(scores) == 2
    nodes = 0

    @lru_cache(None)
    def highest(domain):
        return 2 if domain & at_least[2] else int(bool(domain & at_least[1]))

    def search(domains):
        nonlocal nodes
        nodes += 1
        while True:
            before = domains.copy()
            maxima = [highest(d) for d in domains]
            upper = sum(maxima)
            if upper < goal:
                return False
            for i, cap in enumerate(maxima):
                minimum = max(0, goal-upper+cap)
                domains[i] &= at_least[minimum]
            for r in range(n):
                for c in range(n):
                    across, down = domains[r], domains[n+c]
                    if not (across & ones[c]) or not (down & ones[r]):
                        domains[r] &= zeros[c]
                        domains[n+c] &= zeros[r]
                    if not (across & zeros[c]) or not (down & zeros[r]):
                        domains[r] &= ones[c]
                        domains[n+c] &= ones[r]
                    if not domains[r] or not domains[n+c]:
                        return False
            if domains == before:
                break
        choices = [(d.bit_count(), i) for i, d in enumerate(domains) if d.bit_count() > 1]
        if not choices:
            return True
        _, i = min(choices)
        remaining = domains[i]
        while remaining:
            option = remaining & -remaining
            remaining ^= option
            branch = domains.copy()
            branch[i] = option
            if search(branch):
                return True
        return False

    assert not search([all_words]*(2*n))
    print(f"Independent unrestricted 10 by 10 search rules out 37 clues in {nodes} nodes.")


if __name__ == "__main__":
    check_lines()
    independent_optimum_10()
    digest = sha256()
    for m in range(2, 51):
        score = check_board(m)
        digest.update(f"{5*m} {score}\n".encode("ascii"))
    assert [check_board(m) for m in range(2, 7)] == [36, 80, 144, 228, 332]
    print("All 49 constructed grids from side 10 through 250 pass the length, rotation, connectivity and clue-count checks.")
    print("The scores at 35, 40, 45 and 50 are", *(check_board(m) for m in range(7, 11)))
    print("SHA-256 of the 49 side-length and score pairs:", digest.hexdigest())
