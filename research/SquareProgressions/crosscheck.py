"""Independently cross-check the interval certificate and the finite search."""
from hashlib import sha256
from math import gcd, isqrt
from bisect import bisect_right
from collections import defaultdict
from search import solve


def sieve_square_divisors(limit):
    """Compute tau(r²) for every r by visiting the multiples of each prime."""
    counts = [1] * (limit + 1)
    counts[0] = 0
    for p in range(2, limit + 1):
        if counts[p] != 1:
            continue
        for r in range(p, limit + 1, p):
            v, remainder = 1, r // p
            while remainder % p == 0:
                v += 1
                remainder //= p
            counts[r] *= 2 * v + 1
    return counts


def square_divisors(r):
    """Direct trial division for a single witness, independent of the enumerator."""
    count, q = 1, 2
    while q * q <= r:
        e = 0
        while r % q == 0:
            e += 1
            r //= q
        count *= 2 * e + 1
        q = 3 if q == 2 else q + 2
    return count if r == 1 else 3 * count


def direct_progressions(roots, bound):
    squares = {r * r: r for r in roots}
    for j, y in enumerate(roots):
        if y > bound:
            break
        for x in roots[:j]:
            z = squares.get(2 * y * y - x * x)
            if z is not None:
                yield x, y, z


def main():
    limit = isqrt(2 * 291720 ** 2 - 1)
    counts = sieve_square_divisors(limit)
    groups = defaultdict(list)
    for r in range(1, limit + 1):
        groups[counts[r]].append(r)

    roots = groups[1701]
    assert (limit, len(roots)) == (412554, 35)
    assert list(direct_progressions(roots, 291720)) == [(120120, 291720, 394680)]
    assert next(m for m in groups[567] if gcd(m, 1547) == 1) == 23760
    print("Direct sieve at 284 verified the two minima and the unique minimizing progression.")

    published = sha256()
    exceptions = []
    sieve_agreements = 0
    for n in range(1, 1202):
        (x, y, z), bound = solve(n)
        m = bound // 13
        assert bound == 13 * m and gcd(m, 1547) == 1
        assert square_divisors(m) == 2 * n - 1
        assert 0 < x < y < z and x * x + z * z == 2 * y * y
        assert all(square_divisors(r) == 6 * n - 3 for r in (x, y, z))
        if y < bound:
            exceptions.append(n)
        if n <= 50:
            published.update(f"{n} {y * y}\n".encode("ascii"))
        cutoff = isqrt(2 * bound * bound - 1)
        if cutoff <= limit:
            candidates = groups[6 * n - 3]
            candidates = candidates[:bisect_right(candidates, cutoff)]
            assert next(direct_progressions(candidates, bound)) == (x, y, z)
            assert next(r for r in groups[2 * n - 1] if gcd(r, 1547) == 1) == m
            sieve_agreements += 1

    # SHA-256 of Sajid Hussain's b399993.txt, retrieved 5 December 2026.
    assert published.hexdigest() == "713b7284539e40fa960c03c0cea451e280ae75ea834678f4e8532fbb47204d5a"
    assert exceptions == [
        284, 338, 365, 446, 473, 527, 563, 608, 662, 689, 743, 770,
        788, 851, 878, 932, 938, 1013, 1040, 1094, 1103, 1148, 1175, 1201,
    ]
    print("Reproduced the published first 50 terms and checked every witness through 1201.")
    print(f"The direct sieve also agrees at all {sieve_agreements} indices inside its bound.")
    print(f"First strict failure {exceptions[0]}. Strict failures through 1201: {len(exceptions)}.")


if __name__ == "__main__":
    main()
