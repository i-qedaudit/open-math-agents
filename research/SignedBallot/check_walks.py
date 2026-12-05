"""Independent exact checks for signed weak-prefix walks, using only the Python standard library."""
from argparse import ArgumentParser
from itertools import accumulate, permutations, product
from pathlib import Path


def sign(order):
    inversions = sum(first > second for pos, first in enumerate(order) for second in order[pos + 1:])
    return (-1) ** inversions


def predicted(values):
    order = sorted(range(len(values)), key=lambda i: (-abs(values[i]), values[i]))
    if any((values[j] > 0) != bool(i % 2) for i, j in enumerate(order)):
        return 0
    return sign(order)


def brute(values):
    even = odd = 0
    for order in permutations(range(len(values))):
        if all(x <= 0 for x in accumulate(values[i] for i in order)):
            if sign(order) == 1:
                even += 1
            else:
                odd += 1
    return even, odd


def subset_counts(values):
    size = 1 << len(values)
    sums = [0] * size
    counts = [0] * size
    signed = [0] * size
    counts[0] = signed[0] = 1
    for mask in range(1, size):
        low_bit = mask & -mask
        sums[mask] = sums[mask ^ low_bit] + values[low_bit.bit_length() - 1]
        if sums[mask] > 0:
            continue
        remaining = mask
        while remaining:
            last = remaining & -remaining
            remaining ^= last
            smaller = mask ^ last
            counts[mask] += counts[smaller]
            if remaining.bit_count() % 2:
                signed[mask] -= signed[smaller]
            else:
                signed[mask] += signed[smaller]
    return counts, signed


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--oeis-table", type=Path)
    args = parser.parse_args()
    values = tuple(range(-8, 9))
    _, all_signed = subset_counts(values)
    for mask, actual in enumerate(all_signed):
        alphabet = tuple(x for i, x in enumerate(values) if mask & (1 << i))
        assert actual == predicted(alphabet), (alphabet, actual)
        if sum(alphabet) == 0:
            q = len(alphabet) // 2
            symmetric = set(alphabet) == {-x for x in alphabet}
            expected = (1 if len(alphabet) % 2 == 0 else (-1) ** q) if symmetric else 0
            assert actual == expected, (alphabet, expected, actual)
    print("All 131072 subsets of {-8,...,8} satisfy the classification and the zero-total corollary.")
    checked = 0
    for n in range(7):
        for alphabet in product((-2, 0, 2), repeat=n):
            even, odd = brute(alphabet)
            assert even - odd == predicted(alphabet), (alphabet, even, odd)
            checked += 1
    for alphabet in [(-19, 1, 5, 6, 7), (13, -13, 5, -5, 0, 1, -1),
                     (1, 2, 3, -4, -2, 0), (-10, 9, -8, 7, -2, 1, 0)]:
        even, odd = brute(alphabet)
        assert even - odd == predicted(alphabet)
        checked += 1
    print(f"Direct labelled permutation enumeration agrees for {checked} lists, including repeated values.")
    published = {}
    if args.oeis_table is not None:
        for line in args.oeis_table.read_text().splitlines():
            if line.strip() and not line.lstrip().startswith("#"):
                k, count = map(int, line.split()[:2])
                published[k] = count
    for n in range(17):
        centered = [2 * i + 1 - n for i in range(n)]
        counts, signed = subset_counts(centered)
        expected = 1 if n % 2 == 0 else (-1) ** (n // 2)
        assert signed[-1] == expected
        if n <= 8:
            ev, od = brute(centered)
            assert ev + od == counts[-1] and ev - od == signed[-1]
        if args.oeis_table is not None:
            assert counts[-1] == published[n]
    print("Late-growing even-minus-odd counts agree through size 16; direct permutations agree through size 8.")
    if args.oeis_table is not None:
        print("All 17 total counts agree with the supplied A147681 table.")


if __name__ == "__main__":
    main()
