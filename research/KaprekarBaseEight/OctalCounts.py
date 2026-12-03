"""Verify counts for all catalogue families and literal octal subtraction through width fourteen."""

from itertools import combinations_with_replacement
from collections import Counter
from pathlib import Path
import argparse
from OctalModel import RAY_SEEDS, SPECIAL_SEEDS, orbit


def coefficients(n, start, degrees):
    a = [0] * (n + 1)
    if start <= n:
        a[start] = 1
    for j in degrees:
        for i in range(j, n + 1):
            a[i] += a[i - j]
    return a


def series(n, padded=False):
    tab = {p: [0] * (n + 1) for p in (1, 2, 3, 4, 5, 6, 7, 9, 12)}

    def put(p, start, *ds):
        a = coefficients(n, start, ds)
        tab[p] = [i + j for i, j in zip(tab[p], a)]

    put(1, 1, *((1,) if padded else ()))
    for start, all_ds, fix_ds in (
        (8, (2, 2, 2, 2, 7), (2, 6, 7)),
        (6, (2, 2, 2), (6,)),
    ):
        a = coefficients(n, start, all_ds)
        b = coefficients(n, start, fix_ds)
        for i in range(n + 1):
            assert (a[i] - b[i]) % 3 == 0
            tab[1][i] += b[i]
            tab[3][i] += (a[i] - b[i]) // 3
    put(1, 3, 3)
    put(1, 7, 7, 5)
    put(1, 14, 7, 7)
    for period, first, delta in (
        (2, 11, 7),
        (2, 12, 5),
        (3, 4, 2),
        (5, 13, 7),
        (5, 17, 7),
        (6, 11, 7),
        (9, 13, 7),
        (12, 15, 7),
    ):
        put(period, first, delta)
    for p, h in SPECIAL_SEEDS:
        if padded or h != (1, 0, 0, 0, 0, 0, 0, 1):
            put(p, sum(h))
    return tab


def successor(h):
    word = "".join(str(i) * k for i, k in enumerate(h))
    return int(word[::-1], 8) - int(word, 8)


def catalogue_minima():
    # The periods 2,4,5,6,7,9,12 occur only in the rays and isolated cycles.
    # A symmetric three-cycle starts at width ten, a non-symmetric one at width eight,
    # and all other three-cycles of smallest ordinary width are in the third ray.
    smallest = {1: 0}
    for per, seed in RAY_SEEDS:
        cycle = orbit(seed(1), per)
        v = min(map(successor, cycle))
        smallest[per] = min(smallest.get(per, v), v)
    for p, h in SPECIAL_SEEDS:
        if h == (1, 0, 0, 0, 0, 0, 0, 1):
            continue
        v = min(map(successor, orbit(h, p)))
        smallest[p] = min(smallest.get(p, v), v)
    return smallest


def actual(n):
    seen = set()
    for w in range(1, n + 1):
        for h in combinations_with_replacement("01234567", w):
            s = "".join(h)
            seen.add(int(s[::-1], 8) - int(s, 8))
    allimages = seen.copy()
    cyc = Counter()
    while seen:
        h = next(iter(seen))
        path = []
        where = {}
        while h in seen:
            seen.remove(h)
            where[h] = len(path)
            path.append(h)
            s = "".join(sorted(format(h, "o")))
            h = int(s[::-1], 8) - int(s, 8)
        assert h in allimages
        if h in where:
            cyc[len(format(h, "o")), len(path) - where[h]] += 1
    return cyc


def main():
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument(
        "--oeis-dir", type=Path, help="directory containing the four official b-files"
    )
    args = opts.parse_args()
    seqs = series(100)
    m = catalogue_minima()
    print(
        "Least ordinary members by period:",
        [m.get(i, -1) for i in range(1, 13)],
        flush=True,
    )
    for p in (9, 12):
        print("Octal minimum for period", p, format(m[p], "o"), m[p], flush=True)
    a = actual(14)
    assert a == {(n, p): f[n] for p, f in seqs.items() for n in range(1, 15) if f[n]}
    print(
        "Literal subtraction agrees with every period and count through width fourteen.",
        flush=True,
    )
    if args.oeis_dir:
        for seq in (165103, 165104, 165105, 165106):
            f = args.oeis_dir / f"b{seq}.txt"
            rows = [
                tuple(map(int, s.split()))
                for s in f.read_text().splitlines()
                if s.strip() and not s.startswith("#")
            ]
            assert len(rows) == (7 if seq == 165106 else 70)
            for n, v in rows:
                expect = (
                    m.get(n, -1)
                    if seq == 165106
                    else (
                        seqs[1][n]
                        if seq == 165105
                        else sum(
                            (p if seq == 165104 else 1) * a[n] for p, a in seqs.items()
                        )
                    )
                )
                assert v == expect, (seq, n, v, expect)
        print(
            "All 210 OEIS width counts and all seven published minimum values agree.",
            flush=True,
        )


if __name__ == "__main__":
    main()
