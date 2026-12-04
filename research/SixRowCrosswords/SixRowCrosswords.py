"""Independent checks for the six-row crossword maximum.

A column mask uses one bit per white cell. The finite-state computation works from
the left edge to the midpoint. A separate row-by-row search enumerates small grids.
"""

from functools import cache
from itertools import groupby
from pathlib import Path
import runpy


COLUMNS = sorted({((1 << length) - 1) << start for length in range(3, 7)
                  for start in range(7 - length)})
EMPTY_STATE = (0, 0, 0)
BONUS = {3: 6, 4: 6, 7: 2, 8: 4, 12: 4, 16: 2, 20: 2}
WITNESSES = {
    3: ("...", "...", "...", "...", "...", "..."),
    4: ("....", "....", "....", "....", "....", "...."),
    7: ("...#...", ".......", ".......", ".......", ".......", "...#..."),
    8: ("...#...#", "...#...#", ".......#", "#.......", "#...#...", "#...#..."),
    12: ("...#...#...#", "...#...#...#", "...#.......#", "#.......#...", "#...#...#...", "#...#...#..."),
    16: ("...#...#...##...", "...#...#...#....", "...........#....", "....#...........", "....#...#...#...", "...##...#...#..."),
    20: ("...#...#...#...#...#", "...#...#...#...#...#", "...#...#...........#", "#...........#...#...", "#...#...#...#...#...", "#...#...#...#...#..."),
}


def maximum(n):
    return n + 6 * ((n - 1) // 4) + BONUS.get(n, 0)


def flip(mask):
    return int(f"{mask:06b}"[::-1], 2)


def legal_end(state, new):
    """Every horizontal run ending at the last column must have its previous two cells."""
    first, second, last = state
    return last & ~new & ~(first & second) == 0


@cache
def edges(state):
    _, second, last = state
    return [((second, last, new), (last ^ new).bit_count()) for new in COLUMNS
            if (last == 0 or last & new) and legal_end(state, new)]


def advance(weights):
    future = {}
    for state, value in weights.items():
        for following, gain in edges(state):
            future[following] = max(future.get(following, -1), value + gain)
    return future


@cache
def middle_gains(state, odd):
    """Fold the prefix through a half-turn and check every run touching the join."""
    first, second, last = state
    opposite = flip(last)
    centers = [[col] for col in COLUMNS if col == flip(col)] if odd else [[]]
    gains = []
    for middle in centers:
        if odd:
            center = middle[0]
            if last and not last & center:
                continue
            gain = (last ^ center).bit_count()
        else:
            if not last & opposite:
                continue
            gain = (last ^ opposite).bit_count() // 2
        cursor = state
        for new in middle + [opposite, flip(second), flip(first)]:
            if not legal_end(cursor, new):
                break
            cursor = (cursor[1], cursor[2], new)
        else:
            gains.append(gain)
    return gains


def transfer(max_half_width):
    weights = {EMPTY_STATE: 0}
    full = [0]
    history = []
    for half in range(max_half_width + 1):
        if half:
            weights = advance(weights)
        history.append(weights)
        for odd in ((True,) if half == 0 else (False, True)):
            n = 2 * half + int(odd)
            # Twice the Across count is the total number of color changes along rows
            # with exterior black sentinels. The reflected half supplies the second copy.
            across = max((value + gain for state, value in weights.items()
                          for gain in middle_gains(state, odd)), default=None)
            assert len(full) == n
            full.append(0 if across is None else n + across)
    # Connectivity makes the occupied columns contiguous. Half-turn symmetry allows
    # an equal number of all-black padding columns at the two ends.
    optima = full[:]
    for n in range(2, len(optima)):
        optima[n] = max(optima[n], optima[n - 2])
    return history, optima


def construction(n):
    if n in WITNESSES:
        return WITNESSES[n]
    m = (n - 1) // 4
    base = 4 * m + 1
    center = base // 2
    marks = set(range(4, 4 * m, 4))
    top = "".join("#" if i in marks else "." for i in range(1, base + 1))
    assert top[center] == "."
    top = top[:center] + "." * (n - base) + top[center:]
    return [top] * 3 + [top[::-1]] * 3


def check_board(rows, n, connected):
    assert len(rows) == 6 and all(len(row) == n for row in rows)
    assert all(row == opposite[::-1] for row, opposite in zip(rows, rows[::-1]))
    white = [[char == "." for char in row] for row in rows]
    assert connected(white)
    clues = 0
    for lines in (white, zip(*white)):
        for line in lines:
            lengths = [sum(1 for _ in run) for value, run in groupby(line) if value]
            assert all(length >= 3 for length in lengths)
            clues += len(lengths)
    return clues


if __name__ == "__main__":
    sibling = Path(__file__).resolve().parents[1] / "FerlandRectangles" / "FerlandRectangles.py"
    other = runpy.run_path(str(sibling))
    history, optima = transfer(80)
    assert len(history[16]) == 649
    assert {s: score + 6 for s, score in history[16].items()} == history[18]
    print("All 649 reachable prefix states gain six between half-widths 16 and 18.")
    for n in range(3, 162):
        assert optima[n] == maximum(n)
        assert check_board(construction(n), n, other["connected"]) == maximum(n)
    print("Column enumeration and explicit grids agree at all 159 widths from 3 through 161.")
    print("Exceptional widths and maxima:", ", ".join(f"{n}: {optima[n]}" for n in sorted(BONUS)))
    for n in range(3, 13):
        score, count = other["exact_small"](6, n)
        assert score == maximum(n)
        noun = "board" if count == 1 else "boards"
        print(f"Independent row enumeration at 6 by {n}: maximum {score}, attained by {count} {noun}.")
