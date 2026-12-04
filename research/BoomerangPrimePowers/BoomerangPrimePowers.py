"""Independent integer checks for the A256174 prime-power theorem (Python 3.9+).

Run without arguments to reproduce the calculations and compare their digest
with the 2015 OEIS table. Pass a copy of A256174/a256174_1.txt as the
optional argument to check the published words and their costs row by row.
"""
from argparse import ArgumentParser
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import re


FAMILIES = (
    (2, 1, 3, 1, 2), (3, 2, 7, 2, 3), (5, 3, 17, 3, 4),
    (7, 5, 30, 3, 5), (11, 8, 58, 4, 6), (13, 8, 70, 5, 6),
    (17, 12, 107, 4, 7),
)
EXACT = {2: 4, 3: 9, 4: 7, 5: 20, 7: 33, 8: 13, 9: 23, 11: 62, 13: 75, 16: 25}
TABLE_DIGEST = "c1ecbb5b6e007a73fe6db8374e6efecd3b5a9c020862a93bf98d36db56639e0b"
WITNESS_DIGEST = "ddbdcad7e99e103bae8e6a2e0b9d504af8517ac3dcb47977fa50232e0aa12cb9"


def primes_below(limit):
    sieve = bytearray(b"\x01") * limit
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            start = p*p
            sieve[start::p] = bytes((limit - 1 - start)//p + 1)
    return [p for p in range(2, limit) if sieve[p]]


def measures(x, y):
    """Sum and length of the positive quotients, via ordinary Euclidean division."""
    total = depth = 0
    while y:
        u, rem = divmod(x, y)
        total += u
        depth += 1
        x, y = y, rem
    assert x == 1
    return total - 1, depth


def prefix(p, q):
    """Chronological runs from (1,1) to (p,q), via positive remainders."""
    x, y = p, q
    backwards = []
    while x > y:
        u = (x - 1)//y
        backwards.append(u)
        x, y = y, x-u*y
    assert x == y == 1
    return backwards[::-1]


def endpoint(us):
    a = b = 1
    for u in us:
        assert u >= 1
        a, b = u*a+b, a
    return a, b


def check_families():
    for p, q, slope, depth, ceiling in FAMILIES:
        path = prefix(p, q)
        assert endpoint(path) == (p, q) and len(path) == depth
        assert slope == p*sum(path) + p-q
        assert (1 << ceiling) <= p*p and slope + depth <= p*ceiling
        for j in range(1, p):
            s, d = measures(p, j)
            other = p*s + p-j
            assert other >= slope and other + d >= slope + depth
    print("All 7 affine formulas and their stated reciprocal counts verified.")


def check_census(primes):
    digest = sha256()
    worst_index, first_worst = -1, None
    for p in primes:
        ceiling = (p*p).bit_length() - 1
        center = p*5702887//9227465
        for i in range(24):
            step = (i+1)//2
            q = center + (step if i % 2 else -step)
            if not 0 < q < p:
                continue
            total, depth = measures(p, q)
            if total < ceiling:
                break
        else:
            raise AssertionError(f"no witness at prime {p}")
        path = prefix(p, q)
        assert endpoint(path) == (p, q)
        assert sum(path) == total and len(path) == depth <= q
        assert p*total + p-q + depth <= p*ceiling and (1 << ceiling) <= p*p
        digest.update(f"{p} {q} {total} {depth}\n".encode("ascii"))
        if i > worst_index:
            worst_index, first_worst = i, p
    assert len(primes) == 82025 and sum(p < 16384 for p in primes) == 1900
    assert (worst_index, first_worst) == (22, 339653)
    print(f"Euclidean witnesses for {len(primes)} primes below 2^20; at most {worst_index+1} candidates, first at {first_worst}.")
    print(f"Witness rows (p, q, sum, depth), SHA-256 {digest.hexdigest()}")
    assert digest.hexdigest() == WITNESS_DIGEST


def table_minima(primes):
    result = {}
    for p in primes:
        if p > 10000:
            break
        scales = []
        t = 1
        while p*t <= 10000:
            scales.append(t)
            t *= p
        best = [(10**10, p)] * len(scales)
        for q in range(1, p):
            total, depth = measures(p, q)
            slope = p*total + p-q
            for i, scale in enumerate(scales):
                candidate = slope*scale + depth, depth
                if candidate < best[i]:
                    best[i] = candidate
        for t, pair in zip(scales, best):
            result[p*t] = pair
    return result


def table_hash(rows):
    data = "".join(f"{n} {length} {turns}\n" for n, (length, turns) in sorted(rows.items()))
    return sha256(data.encode("ascii")).hexdigest()


def check_source(path, result):
    rows = {}
    for line in path.read_text().splitlines():
        if re.fullmatch(r"\s*\d+(?:\s+\d+){4,}\s*", line):
            n, length, turns, last, *us = map(int, line.split())
            if n not in result:
                continue
            a, b = endpoint(us)
            assert n*b + last*a == n*a and len(us) == turns
            assert n*sum(us) + turns + last == length
            if n in rows:
                assert rows[n] == (length, turns)
            rows[n] = length, turns
    assert rows == result and table_hash(rows) == TABLE_DIGEST


def advance(states, n, forward):
    new = set()
    for a, b in states:
        new.add((b, a))
        u, v = (a*n + b if forward else a*n - b), b*n
        if u > 0:
            g = gcd(u, v)
            new.add((u//g, v//g))
    return new


def check_short_words():
    # Any shorter return can be extended to length L-1 using reciprocals at 1.
    # After the compulsory addition there are L-2 steps to split between the two searches.
    for n in (2, 3, 4, 5, 7, 8, 9):
        length = EXACT[n]
        left = {(n+1, n)}
        right = {(1, 1)}
        first = (length-2)//2
        for _ in range(first):
            left = advance(left, n, True)
        for _ in range(length-2-first):
            right = advance(right, n, False)
        assert left.isdisjoint(right)
        assert not advance(left, n, True).isdisjoint(right)
    print("Unrestricted bidirectional search verified the exact minima at n = 2, 3, 4, 5, 7, 8, 9.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path)
    args = parser.parse_args()
    primes = primes_below(1 << 20)
    check_families()
    check_census(primes)
    check_short_words()
    minima = table_minima(primes)
    assert all(minima[n][0] == v for n, v in EXACT.items())
    assert len(minima) == 1280
    print(f"OEIS comparison: all {len(minima)} prime powers through 10000, including {len(EXACT)} published unrestricted values.")
    digest = table_hash(minima)
    print(f"Sorted rows (n, minimum, fewest reciprocals), SHA-256 {digest}")
    assert digest == TABLE_DIGEST
    if args.table:
        check_source(args.table, minima)
        print("All original OEIS prime-power rows, including their complete returning words, matched.")


if __name__ == "__main__":
    main()
