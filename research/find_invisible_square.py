"""Find a 5 by 5 invisible square using the selected prime divisors."""

from functools import cache
from itertools import combinations, product
from math import gcd, prod


def axis_coordinates(primes, limit):
    period = 6 * prod(primes)
    crt = [
        (period // p) * pow(period // p, -1, p) for p in primes
    ]

    @cache
    def choose(mask, count):
        indices = [i for i in range(len(primes)) if mask & (1 << i)]
        return [
            (sum(1 << i for i in selected), sum(crt[i] for i in selected))
            for selected in combinations(indices, count)
        ]

    # Start at residue zero modulo six on both axes. Primes 2 and 3 cover
    # 12 cells. The five rows have 1, 5, 2, 3, 2 uncovered cells.
    all_primes = (1 << len(primes)) - 1
    coordinates = set()
    for row1, w1 in choose(all_primes, 5):
        after1 = all_primes ^ row1
        for row3, w3 in choose(after1, 3):
            after3 = after1 ^ row3
            for row2, w2 in choose(after3, 2):
                after2 = after3 ^ row2
                for _, w4 in choose(after2, 2):
                    # The last prime is assigned to row zero.
                    t = -(w1 + 2 * w2 + 3 * w3 + 4 * w4) % period
                    for corner in (t, (-4 - t) % period):
                        if 0 < corner <= limit:
                            coordinates.add(corner)
    return sorted(coordinates)


def find_square(primes, limit):
    coordinates = axis_coordinates(primes, limit)
    pairs = (
        (x * x + y * y, x, y)
        for x, y in combinations(coordinates, 2)
        if all(gcd(x+i, y+j) > 1 for i, j in product(range(5), repeat=2))
    )
    return min(pairs)


if __name__ == "__main__":
    # The search concerns this prime set and coordinate bound.
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 67, 103)
    squared_distance, x, y = find_square(primes, 10**13)
    print(f"Lower corner ({x}, {y})")
    print(f"Squared distance {squared_distance}")
