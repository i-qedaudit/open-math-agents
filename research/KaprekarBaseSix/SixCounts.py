"""Check the base-six cycle enumerators and optional three official OEIS data files."""

import argparse
from itertools import combinations_with_replacement
from pathlib import Path

SPECIAL = (
    ("05", "41", "23"),
    ("1554", "4042", "4132", "3043", "3552", "3133"),
    ("31533", "35552"),
    ("205544", "525521", "432222"),
    (
        "31104443",
        "43255222",
        "33204323",
        "41055442",
        "54155311",
        "44404112",
        "43313222",
    ),
)


def subtract(word):
    low = sorted(word)
    return int("".join(low[::-1]), 6) - int("".join(low), 6)


def word6(n, width=1):
    digits = []
    while n:
        n, d = divmod(n, 6)
        digits.append(str(d))
    return "".join(reversed(digits)).zfill(width)


def rational_coefficients(n, terms):
    out = [0] * (n + 1)
    for start, den, sign in terms:
        t = [0] * (n + 1)
        if start > n:
            continue
        t[start] = sign
        for degree in den:
            for i in range(degree, n + 1):
                t[i] += t[i - degree]
        out = [x + y for x, y in zip(out, t)]
    return out


def formulas(n):
    # Width counts for each least period in the ordinary unpadded convention.
    return {
        1: rational_coefficients(
            n,
            [(1, (), 1), (6, (2, 4, 5), 1), (0, (3, 5), 1), (0, (), -1), (6, (4,), 1)],
        ),
        2: rational_coefficients(
            n, [(8, (2, 2, 4, 5), 1), (8, (4, 2), 1), (7, (2,), 1), (5, (), 1)]
        ),
        3: rational_coefficients(n, [(6, (), 1)]),
        6: rational_coefficients(n, [(4, (), 1)]),
        7: rational_coefficients(n, [(8, (), 1)]),
    }


def catalogue_counts(n):
    def add(i, p):
        if i <= n:
            table[p][i] += 1

    table = {p: [0] * (n + 1) for p in (1, 2, 3, 6, 7)}
    add(1, 1)
    for q in range(1, n // 2 + 1):
        for a in range(n - 2 * q + 1):
            for t in range(a + 1, (n - 2 * q - a) // 4 + 1):
                for u in range(t, (n - 2 * q - a - 2 * t) // 2 + 1):
                    add(2 * q + a + 2 * (t + u), 1 if u == t else 2)
    for t in range(1, n // 3 + 1):
        for x in range(t + 1):
            add(3 * t + 2 * x, 1)
    for x in range(n // 4 + 1):
        for v in range(x, (n - 6) // 2 - x + 1):
            add(6 + 2 * (x + v), 1 if x == v else 2)
    for t in range(1, (n - 5) // 2 + 1):
        add(2 * t + 5, 2)
    for orbit in SPECIAL:
        assert all(
            word6(subtract(x), len(x)) == orbit[(i + 1) % len(orbit)]
            for i, x in enumerate(orbit)
        )
        if not any(x.startswith("0") for x in orbit):
            add(len(orbit[0]), len(orbit))
    return table


def literal_counts(n):
    images = set()
    for width in range(1, n + 1):
        for w in combinations_with_replacement("012345", width):
            images.add(subtract(w))
    todo = images.copy()
    cycles = {}
    while todo:
        x = next(iter(todo))
        at = {}
        path = []
        while x in todo:
            todo.remove(x)
            at[x] = len(path)
            path.append(x)
            x = subtract(word6(x))
        assert x in images
        if x in at:
            cycle = path[at[x] :]
            key = len(word6(x)), len(cycle)
            cycles[key] = cycles.get(key, 0) + 1
    return cycles


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--oeis-dir",
        type=Path,
        help="directory containing b165064.txt, b165065.txt, b165066.txt",
    )
    args = p.parse_args()
    rows = formulas(100)
    assert rows == catalogue_counts(100)
    literal = literal_counts(18)
    assert literal == {
        (n, p): v[n] for n in range(1, 19) for p, v in rows.items() if v[n]
    }
    print(
        "All coefficient formulas agree with the catalogue through width 100 and direct subtraction through width 18."
    )
    if args.oeis_dir:
        for seq in (165064, 165065, 165066):
            filename = args.oeis_dir / f"b{seq}.txt"
            entries = dict(
                tuple(map(int, line.split()))
                for line in filename.read_text().splitlines()
                if line.strip() and not line.startswith("#")
            )
            assert set(entries) == set(range(1, 101))
            for n, k in entries.items():
                if seq == 165064:
                    value = sum(v[n] for v in rows.values())
                elif seq == 165065:
                    value = sum(p * v[n] for p, v in rows.items())
                else:
                    value = rows[1][n]
                assert value == k, (seq, n, value, k)
        print("All 300 published OEIS counts agree.")


if __name__ == "__main__":
    main()
