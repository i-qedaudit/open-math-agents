"""Compute the signed pinned sums directly from the monomial walks."""

import argparse
from functools import cache
from itertools import permutations
from math import factorial, perm, prod
from pathlib import Path


def signed_counts(order):
    """Combine the signed prefix and suffix counts at every possible pin."""
    m = 2 * order - 1
    full = (1 << m) - 1

    @cache
    def height(mask):
        if mask == 0:
            return 0
        bit = mask & -mask
        return height(mask ^ bit) + bit.bit_length() - order

    def transitions(mask):
        available = full ^ mask
        while available:
            bit = available & -available
            available ^= bit
            degree = height(mask) + bit.bit_length()
            if degree >= order:
                # Placing this label to the left adds inversions with smaller chosen labels.
                sign = (-1) ** ((mask & (bit - 1)).bit_count())
                yield mask | bit, sign * perm(degree, order)

    @cache
    def completions(mask):
        if mask == full:
            return 1
        return sum(weight * completions(nxt) for nxt, weight in transitions(mask))

    prefix = {0: 1}
    pins = []
    for _ in range(m + 1):
        pins.append(sum(value * completions(mask) for mask, value in prefix.items()
                        if height(mask) == 0))
        following = {}
        for mask, value in prefix.items():
            for nxt, weight in transitions(mask):
                following[nxt] = following.get(nxt, 0) + value * weight
        prefix = following

    denominator = prod(factorial(i) for i in range(m + 1))
    assert all(value % denominator == 0 for value in pins)
    return [value // denominator for value in pins]


def enumerate_words(order):
    """Construct every permutation that can have a nonzero outer evaluation."""
    m = 2 * order - 1
    totals = [0] * (m + 1)
    for word in permutations(range(1, m + 1)):
        degree = 0
        cuts = [0]
        weight = 1
        for k, exponent in enumerate(reversed(word), 1):
            degree += exponent
            if degree < order:
                break
            weight *= perm(degree, order)
            degree -= order
            if degree == 0:
                cuts.append(k)
        else:
            assert degree == 0
            inversions = sum(x > y for i, x in enumerate(word) for y in word[i + 1:])
            for k in cuts:
                totals[k] += (-1) ** inversions * weight

    denominator = prod(factorial(i) for i in range(m + 1))
    assert all(value % denominator == 0 for value in totals)
    return [value // denominator for value in totals]


def read_table(path):
    with path.open() as table:
        return dict(tuple(map(int, line.split())) for line in table
                    if line.strip() and not line.lstrip().startswith("#"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oeis-table", type=Path, help="two-column OEIS A392714 table")
    args = parser.parse_args()
    table = read_table(args.oeis_table) if args.oeis_table else {}
    cases = 0
    for p in range(1, 10):
        pins = signed_counts(p)
        if p <= 4:
            assert pins == enumerate_words(p)
        if table:
            assert pins[0] == table[p]
        assert pins[0] > 0
        for k, value in enumerate(pins):
            assert value == (-1) ** (k * p + k * (k + 1) // 2) * pins[0]
        signs = "".join("+" if value > 0 else "-" for value in pins)
        print(f"p={p}, c(p)={pins[0]}, signs {signs}")
        cases += len(pins)
    print(f"Verified {cases} pinned sums for orders 1 through 9.")
    print("Direct permutation enumeration agrees through order 4.")
    if table:
        print("All nine unpinned constants agree with the supplied OEIS table.")


if __name__ == "__main__":
    main()
