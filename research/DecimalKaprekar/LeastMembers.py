"""Least ordinary member of every decimal Kaprekar period, after the all-width exclusion."""

from itertools import combinations_with_replacement
from collections import defaultdict


def run():
    starts = set()
    for n in range(1, 12):
        for ds in combinations_with_replacement("0123456789", n):
            s = "".join(ds)
            starts.add(int(s[::-1]) - int(s))
    seen = set()
    minima = {}
    cycles = defaultdict(int)
    for seed in starts:
        x = seed
        path = []
        when = {}
        while x not in seen and x not in when:
            when[x] = len(path)
            path.append(x)
            ds = "".join(sorted(str(x)))
            x = int(ds[::-1]) - int(ds)
            assert x in starts
        if x in when:
            orbit = path[when[x] :]
            p = len(orbit)
            first = min(orbit)
            minima[p] = min(minima.get(p, first), first)
            cycles[p] += 1
        seen.update(path)
    assert minima == {
        1: 0,
        2: 53955,
        3: 64308654,
        4: 61974,
        5: 86420987532,
        7: 420876,
        8: 7509843,
        14: 753098643,
    }
    print(
        "Distinct outputs",
        len(starts),
        "least values",
        sorted(minima.items()),
        "cycles",
        sorted(cycles.items()),
    )


if __name__ == "__main__":
    run()
