"""Check the OEIS minimum, stripe exceptions, and complete small positive fibers."""
from collections import Counter, defaultdict
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys


LIMIT = 1_000_000
OEIS_HASH = "b3c523aa3961911483116a0aa22221bd0a78f5ef2e7ac9ff766bb176f3c4cffe"
ZENODO_HASH = "4c87d53b7eb59448d27cd25487b8bdbed8c3d584c543b645504616848262d0dc"


def arithmetic_tables(limit):
    phi = list(range(limit + 1))
    prime = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if phi[p] == p:
            prime[p] = 1
            for n in range(p, limit + 1, p):
                phi[n] -= phi[n] // p
    # n itself is always an eligible divisor. Visit every other eligible divisor as well.
    gap = [abs(n - n * phi[n]) for n in range(limit + 1)]
    for d in range(2, limit // 2 + 1):
        center = d * phi[d]
        for n in range(d + d, limit + 1, d):
            value = abs(n - center)
            if value < gap[n]:
                gap[n] = value
    return gap, prime


def check_table(gap, stop, digest, filename=None):
    data = "".join(f"{n} {gap[n]}\n" for n in range(2, stop + 1)).encode()
    assert sha256(data).hexdigest() == digest
    if filename:
        assert data == Path(filename).read_bytes()


def main(arguments):
    gap, prime = arithmetic_tables(LIMIT)
    check_table(gap, 1000, OEIS_HASH, arguments[0] if arguments else None)
    check_table(gap, 10000, ZENODO_HASH, arguments[1] if len(arguments) > 1 else None)
    print("Reproduced 999 OEIS values and 9,999 values in Colmant's research table.")

    primes = [p for p in range(2, isqrt(LIMIT) + 2) if prime[p]]
    thresholds = {p * (p - 1): p for p in primes}
    observed = defaultdict(set)
    for n in range(2, LIMIT + 1):
        q = thresholds.get(n - gap[n])
        if q:
            assert n % q == 0
            if not prime[n // q]:
                observed[q].add(n)
    previous = 0
    for q in primes:
        exceptional = observed[q]
        assert all(n <= q**3 for n in exceptional)
        assert all(n <= q*q*(q-1) or n == q**3 for n in exceptional)
        if q**3 <= LIMIT:
            if q == 2:
                assert exceptional == {2}
            else:
                assert max(exceptional) == q**3
            if q >= 7:
                cutoff = q*q*(q-1)
                predicted = {q*r*s for r in primes if r <= q for s in primes
                             if r <= s <= q and 2*r*s > q*(q-1)}
                assert {n for n in exceptional if 2*n > cutoff} == predicted
                assert max(exceptional - {q**3}) == q*q*previous
        for r in range(2, LIMIT // q + 1):
            if not prime[r]:
                continue
            n = q*r
            if n > q**3:
                assert gap[n] + q*(q-1) == n
            if q < r:
                assert (gap[n] + q*(q-1) == n) == (2*n <= r*(r-1) + q*(q-1))
        previous = q
    for q in (2, 3, 5, 7, 11):
        print(f"E({q}) = {sorted(observed[q])}")
    print(f"Checked all stripe exceptions visible through n = {LIMIT:,}.")

    # A valid level v has n <= v^2. This makes every fiber below the stated cutoff complete.
    level_limit = isqrt(LIMIT)
    fibers = Counter(v for v in gap[2:] if 1 <= v <= level_limit)
    for v in range(1, level_limit + 1):
        divisors = [d for d in range(1, v+1) if v % d == 0]
        tau = len(divisors)
        size = fibers[v]
        assert size <= tau - 1 + tau // 2
        assert (size == 2*(tau-1)) == (v == 1 or (prime[v] and v % 2 == 1))
    print(f"Checked all {level_limit:,} complete positive fibers through v = {level_limit:,}.")


if __name__ == "__main__":
    main(sys.argv[1:])
