"""Independent integer checks for the delayed recurrences and their crossings."""

import argparse
from math import isqrt
from pathlib import Path
from urllib.request import Request, urlopen


def beatty(n):
    return (n + isqrt(5 * n * n)) // 2


def g(n):
    return beatty(n + 1) - (n + 1)


def recurrence(k, size):
    values = [0] * size
    for n in range(k, size):
        values[n] = n - values[values[n - k]]
    return values


def check_blocks(k, values):
    for q, start in enumerate(range(0, len(values), k)):
        base = k * g(q)
        step = g(q) - g(q - 1) if q else 0
        for offset, observed in enumerate(values[start:start + k]):
            assert observed == base + offset * step, (k, q, offset, observed)


def check_tree(k, values):
    assert values[k:2 * k] == list(range(k, 2 * k))
    start = 2 * k
    states = [0]
    fib_d, fib_next = 0, 1
    while True:
        assert len(states) == fib_next and sum(states) == fib_d
        cursor = start + k * len(states)
        predicted = []
        next_states = []
        for index, state in enumerate(states):
            parent = start + index * k
            predicted.extend(range(parent, parent + k))
            next_states.append(1)
            if state == 1:
                predicted.extend([parent] * k)
                next_states.append(0)
        amount = min(len(values) - cursor, len(predicted))
        if amount > 0:
            assert values[cursor:cursor + amount] == predicted[:amount], (k, start)
        if amount < len(predicted):
            return
        start, states = cursor, next_states
        fib_d, fib_next = fib_next, fib_d + fib_next


def completed(blocks):
    # floor(blocks / phi**2) computed with integers, including the zero case.
    return 2 * blocks - beatty(blocks) - int(blocks > 0)


def check_crossings(k, values):
    observed = {
        (i, j) for j, low in enumerate(values)
        for i in range(j) if values[i] > low
    }
    expected = set()
    rank = 1
    while True:
        upper_parent = k * beatty(rank)
        lower_start = k * (beatty(rank) + rank)
        if lower_start >= len(values):
            break
        for i in range(lower_start - k + 1, lower_start):
            for j in range(lower_start, min(lower_start + k, len(values))):
                assert values[i] == upper_parent + i - (lower_start - k)
                assert values[j] == upper_parent
                expected.add((i, j))
        rank += 1
    assert expected == observed, (k, expected ^ observed)

    ends = [0] * len(values)
    for _, j in observed:
        ends[j] += 1
    count = 0
    for n in range(len(values) + 1):
        blocks, remainder = divmod(n, k)
        whole = k * (k - 1) * completed(blocks)
        partial = remainder * (k - 1) * (completed(blocks + 1) - completed(blocks))
        assert count == whole + partial, (k, n, count)
        if n < len(values):
            count += ends[n]
    return len(observed)


def check_oeis(directory, fetch):
    count = 0
    for k, sequence in enumerate(("163873", "163874", "163875"), start=2):
        name = f"b{sequence}.txt"
        if fetch:
            request = Request(f"https://oeis.org/A{sequence}/{name}",
                              headers={"User-Agent": "PlattCrossings/1.0"})
            with urlopen(request, timeout=45) as response:
                lines = response.read().decode("utf-8").splitlines()
        else:
            lines = (directory / name).read_text().splitlines()
        values = recurrence(k, 10_001)
        terms = [tuple(map(int, line.split())) for line in lines
                 if line.strip() and not line.lstrip().startswith("#")]
        assert terms[:len(values)] == list(enumerate(values)), sequence
        check_blocks(k, values)
        count += len(values)
    print(f"Matched {count:,} OEIS table entries for lags 2, 3, and 4.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--oeis-dir", type=Path, help="directory with the three OEIS b-files")
    source.add_argument("--fetch-oeis", action="store_true", help="download the three OEIS b-files")
    args = parser.parse_args()

    pair_count = 0
    for k in range(1, 65):
        values = recurrence(k, 100_001)
        check_blocks(k, values)
        check_tree(k, values)
        pair_count += check_crossings(k, values[:720])
    print("Matched 6,400,064 recurrence values for lags 1 through 64.")
    print(f"Matched all {pair_count:,} strict inversions among the first 720 labels at those lags.")
    print("Checked all 721 prefix lengths at each lag and the generated tree through label 100,000.")
    if args.oeis_dir or args.fetch_oeis:
        check_oeis(args.oeis_dir, args.fetch_oeis)


if __name__ == "__main__":
    main()
