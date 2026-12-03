"""Reproduce the nearest hidden cube in the integer lattice using Python 3."""

from itertools import combinations, product
from math import gcd, isqrt


def prime_counts(limit):
    """Return the number of distinct prime divisors of every integer up to limit."""
    counts = bytearray(limit + 1)
    for prime in range(2, limit + 1):
        if counts[prime] == 0:
            for multiple in range(prime, limit + 1, prime):
                counts[multiple] += 1
    return counts


def corner_gcds(x, y, z):
    return tuple(
        gcd(x + i, y + j, z + k) for i, j, k in product(range(2), repeat=3)
    )


def verify():
    witness = (107184, 196910, 329120)
    assert min(corner_gcds(*witness)) > 1
    radius_squared = sum(t * t for t in witness)
    limit = isqrt(radius_squared)
    counts = prime_counts(limit + 1)

    # The four vertices of each face need different witness primes.
    coordinates = [
        t for t in range(1, limit + 1) if counts[t] >= 4 and counts[t + 1] >= 4
    ]
    edges = {x: set() for x in coordinates}
    # If two axes were equal, a corner would contain consecutive integers.
    # For different axes each of the four edges needs two different primes.
    for x, y in combinations(coordinates, 2):
        if (
            counts[gcd(x, y)] >= 2
            and counts[gcd(x, y + 1)] >= 2
            and counts[gcd(x + 1, y)] >= 2
            and counts[gcd(x + 1, y + 1)] >= 2
        ):
            edges[x].add(y)

    triangles = 0
    solutions = []
    for x, neighbors in edges.items():
        for y in neighbors:
            for z in neighbors.intersection(edges[y]):
                triangles += 1
                if x * x + y * y + z * z <= radius_squared and min(corner_gcds(x, y, z)) > 1:
                    solutions.append((x, y, z))

    print(f"Coordinate bound {limit:,}")
    print(f"Candidate coordinates {len(coordinates):,}")
    print(f"Compatible pairs {sum(map(len, edges.values())):,}")
    print(f"Triangles {triangles:,}")
    print(f"Solutions in the closed ball {sorted(solutions)}")
    print(f"Minimum squared distance {radius_squared:,}")
    print(f"Corner gcds {corner_gcds(*witness)}")
    assert solutions == [witness]


if __name__ == "__main__":
    verify()
