"""Verify the six-row black-square distributions by a column recurrence and a row enumeration."""
from collections import Counter
from functools import cache
from pathlib import Path
import subprocess
import tempfile

ROWS = range(6)
PALETTE = tuple(((1 << size) - 1) << i for size in range(3, 7) for i in range(7 - size))
EMPTY = (0,) * 6


@cache
def arrows(state):
    arcs = [(EMPTY, 0, 6)] if state == EMPTY else []
    for mask in PALETTE:
        color = [(mask >> i) & 1 for i in ROWS]
        if any(0 < age < 3 and not c for age, c in zip(state, color)):
            continue
        if state != EMPTY and not any(age and c for age, c in zip(state, color)):
            continue
        dest = tuple(min(3, age + 1) if c else 0 for age, c in zip(state, color))
        changes = sum(bool(age) != bool(c) for age, c in zip(state, color))
        arcs.append((dest, 2 + changes, color.count(0)))
    return arcs


@cache
def stops(state, odd):
    result = [(0, 3 if odd else 0)] if state == EMPTY else []
    opposite = state[::-1]
    if not odd:
        if any(a and b for a, b in zip(state, opposite)) and all(a + b not in (1, 2) for a, b in zip(state, opposite)):
            changes = sum(bool(a) != bool(b) for a, b in zip(state, opposite))
            result.append((changes // 2, 0))
        return result
    for mask in (30, 63):
        color = [(mask >> i) & 1 for i in ROWS]
        if state != EMPTY and not any(a and c for a, c in zip(state, color)):
            continue
        if any((a + 1 + b < 3) if c else (a in (1, 2) or b in (1, 2))
               for a, b, c in zip(state, opposite, color)):
            continue
        changes = sum(bool(age) != bool(c) for age, c in zip(state, color))
        result.append((1 + changes, color.count(0) // 2))
    return result


def add(table, state, score, histogram, offset):
    best, counts = table.get(state, (-1, None))
    if score < best:
        return
    if score > best:
        counts = Counter()
        table[state] = score, counts
    for i, multiplicity in histogram.items():
        counts[i + offset] += multiplicity


def aligned(a, b, c):
    if a.keys() != b.keys() or b.keys() != c.keys():
        return False
    for state, (h, p) in a.items():
        k, q = b[state]
        l, r = c[state]
        if (k - h, l - k) != (10, 10):
            return False
        degrees = set(r) | {j + 3 for j in q} | {j + 6 for j in p}
        if any(p[j - 6] + r[j] != 2 * q[j - 3] for j in degrees):
            return False
    return True


ODD_BASE = (10, 48, 144, 304, 488, 618, 626, 520, 344, 178, 66, 16)
ODD_STEP = (2, 12, 40, 90, 152, 200, 210, 176, 116, 58, 20, 4)
EVEN_BASE = (14, 92, 356, 956, 1958, 3170, 4156, 4472, 3964, 2882, 1676, 752, 238, 44)
EVEN_STEP = (2, 16, 68, 194, 412, 684, 914, 996, 888, 642, 368, 160, 48, 8)


def verify():
    states = {EMPTY}
    while True:
        new = {d for s in states for d, _, _ in arrows(s)} - states
        if not new:
            break
        states.update(new)
    assert len(states) == 234 and sum(len(arrows(s)) for s in states) == 906
    assert [sum(len(stops(s, o)) for s in states) for o in (False, True)] == [90, 181]
    print("234 states, 906 labeled transitions, 90 even and 181 odd closing choices.")
    results = {}
    for odd, seed in ((False, 15), (True, 10)):
        layer = {}
        for s in states:
            for g, b in stops(s, odd):
                add(layer, s, g, {0: 1}, b)
        history = []
        for t in range(38):
            history.append(layer)
            score, counts = layer[EMPTY]
            n = 2 * t + int(odd)
            results[n] = score, {2*j: k for j, k in counts.items()}
            if t >= seed + 4:
                assert aligned(history[t-4], history[t-2], layer)
            nxt = {}
            for s in states:
                for d, g, b in arrows(s):
                    if d in layer:
                        h, q = layer[d]
                        add(nxt, s, h + g, q, b)
            layer = nxt
        print(f"All statewise polynomial identities hold at half-widths {seed}, {seed+2}, {seed+4} for {'odd' if odd else 'even'} boards.")
    for n, (score, counts) in sorted(results.items()):
        if n % 4 == 3 and n >= 23:
            k = (n - 23) // 4
            base, step, low, high, total = ODD_BASE, ODD_STEP, 24, 53, 3362 + 1080*k
        elif n % 4 == 0 and n >= 32:
            k = (n - 32) // 4
            base, step, low, high, total = EVEN_BASE, EVEN_STEP, 36, 74, 24730 + 5400*k
        else:
            continue
        assert counts == {low + 6*k + 2*j: a + k*b for j,(a,b) in enumerate(zip(base,step))}
        assert score == high + 10*k and sum(counts.values()) == total
    with tempfile.TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "row-search")
        source = Path(__file__).with_name("SixRowEnumeration.cpp")
        subprocess.run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", str(source), "-o", binary], check=True)
        for n in range(3, 57):
            if n > 12 and n % 4 not in (0, 3):
                continue
            score, counts = results[n]
            line = subprocess.check_output([binary, str(n), str(score)], text=True).split()
            actual = dict(tuple(map(int, item.split("="))) for item in line[2:])
            assert tuple(map(int, line[:2])) == (n, score) and actual == counts
            print(f"Width {n} has {sum(counts.values())} optimal grids, {score} clues and black counts {min(counts)} to {max(counts)} in steps of two.")


if __name__ == "__main__":
    verify()
