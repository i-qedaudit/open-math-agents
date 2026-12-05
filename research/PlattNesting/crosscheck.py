"""Check the formulas against direct evaluation of Platt's original recurrence."""
import argparse
from bisect import bisect_left
from pathlib import Path
from urllib.request import Request, urlopen


def recurrence(depth, lag, size):
    values = [0] * size
    for n in range(lag, size):
        x = n - lag
        for _ in range(depth):
            x = values[x]
        values[n] = n - x
    return values


def level_check(values, depth, lag):
    d = depth - 1
    start = 2 * lag
    states = [d]
    boundaries = [2]
    while start < len(values):
        cursor = start + lag * len(states)
        boundaries.append(cursor // lag)
        predicted, next_states = [], []
        for m, state in enumerate(states):
            parent = start + m * lag
            predicted.extend(range(parent, parent + lag))
            if state == 0:
                predicted.extend([parent] * lag)
                next_states.extend((0, d))
            else:
                next_states.append(state - 1)
        size = min(len(predicted), max(0, len(values) - cursor))
        assert values[cursor:cursor + size] == predicted[:size], (depth, lag, start)
        start, states = cursor, next_states
    for e, value in enumerate(boundaries):
        if e <= depth:
            assert value == e + 2
        if e >= depth:
            assert value + 1 == boundaries[e - 1] + boundaries[e - depth]


def crossing_check(values, unit, depth, lag):
    nmax = len(values)
    predicted = set()
    for t in range(1, nmax):
        q = t
        for _ in range(depth):
            q = bisect_left(unit, q)
        if lag * (q + 1) >= nmax:
            break
        predicted.update((lag*q+r, lag*(q+1)+h)
                         for r in range(1, lag) for h in range(lag)
                         if lag*(q+1)+h < nmax)
    observed = {(i, j) for j, right in enumerate(values)
                for i in range(j) if values[i] > right}
    assert observed == predicted, (depth, lag, observed ^ predicted)
    endings = [0] * (nmax + 1)
    for _, j in observed:
        endings[j + 1] += 1
    count = 0
    for n, increment in enumerate(endings):
        count += increment
        q, r = divmod(n, lag)
        c0 = q - 1 - unit[q-1] if q else 0
        c1 = q - unit[q]
        assert count == lag*(lag-1)*c0 + r*(lag-1)*(c1-c0), (depth, lag, n)
    return len(observed)


def orders():
    comparisons = 0
    exceptions = 0
    for depth in range(1, 49):
        qlast = depth + 3 + (depth + 1)*(depth + 2)//2
        ranks = {depth + 3 + i*(i+1)//2 for i in range(1, depth + 2)}
        for lag in (1, 2, 3, 5, 8):
            size = lag*(qlast + 400) + 1
            a, b = recurrence(depth, lag, size), recurrence(depth + 1, lag, size)
            found = {n for n in range(size) if a[n] > b[n]}
            expected = {lag*q+r for q in ranks for r in range(1, lag)}
            assert found == expected, (depth, lag, found ^ expected)
            assert all(a[n]-b[n] == n % lag for n in found)
            assert len(found) == (depth+1)*(lag-1)
            comparisons += size
            exceptions += len(found)
    return comparisons, exceptions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--oeis-dir", type=Path)
    source.add_argument("--fetch-oeis", action="store_true")
    args = parser.parse_args()
    size, small = 20001, 480
    terms = inversions = prefixes = 0
    for depth in range(1, 13):
        unit = recurrence(depth, 1, size + 2)
        for lag in range(1, 17):
            values = recurrence(depth, lag, size)
            for n, observed in enumerate(values):
                q, r = divmod(n, lag)
                delta = unit[q] - unit[q-1] if q else 0
                assert observed == lag*unit[q] + r*delta, (depth, lag, n)
            terms += size
            level_check(values, depth, lag)
            inversions += crossing_check(values[:small], unit, depth, lag)
            prefixes += small+1
    print(f"Matched {terms:,} recurrence values and the ordered level construction.")
    print(f"Matched all {inversions:,} strict inversions and {prefixes:,} finite prefix counts.")
    comparisons, exceptions = orders()
    print(f"Matched {exceptions:,} reversals in {comparisons:,} adjacent-depth comparisons.")
    if args.oeis_dir or args.fetch_oeis:
        if args.oeis_dir:
            table = (args.oeis_dir / "b165565.txt").read_text()
        else:
            url = "https://oeis.org/A165565/b165565.txt"
            with urlopen(Request(url, headers={"User-Agent": "PlattNesting/1.0"}), timeout=30) as response:
                table = response.read().decode()
        rows = [tuple(map(int, line.split())) for line in table.splitlines()
                if line.strip() and not line.lstrip().startswith("#")]
        assert rows == list(enumerate(recurrence(3, 3, 10001)))
        print("Matched all 10,001 entries in the published OEIS A165565 table.")


if __name__ == "__main__":
    main()
