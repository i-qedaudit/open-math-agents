"""Compare exact exponent enumeration with a direct sieve and the OEIS b-file."""

from collections import Counter
from hashlib import sha256
from math import comb, isqrt


def small_primes(limit):
    primes = []
    for n in range(2, limit + 1):
        if all(n % p for p in primes if p <= isqrt(n)):
            primes.append(n)
    return primes


def possible_supports(cutoff):
    """Every member at or below the cutoff satisfies 2**sum(p-1) <= cutoff."""
    budget = cutoff.bit_length() - 1
    primes = small_primes(budget + 1)

    def extend(prefix, start, remaining):
        yield prefix
        for i in range(start, len(primes)):
            p = primes[i]
            if p - 1 > remaining:
                break
            yield from extend(prefix + (p,), i + 1, remaining - (p - 1))

    return extend((), 0, budget)


def members_on(support, cutoff):
    if not support:
        yield 1
        return
    total = sum(p - 1 for p in support)
    pivot, *others = support
    minimum = pivot ** total
    if minimum > cutoff:
        return

    def distribute(index, available, value):
        if index == len(others):
            yield value
            return
        prime = others[index]
        # Leave one exponent for the pivot and each later nonpivot.
        largest = available - (len(others) - index)
        for amount in range(1, largest + 1):
            value = (value // pivot) * prime
            if value > cutoff:
                break
            yield from distribute(index + 1, available - amount, value)

    yield from distribute(0, total, minimum)


def direct_sieve(limit):
    """Compute omega, Omega and the distinct-prime sum independently by sieving."""
    omega = bytearray(limit + 1)
    big_omega = bytearray(limit + 1)
    prime_sum = [0] * (limit + 1)
    for p in range(2, limit + 1):
        if omega[p]:
            continue
        for n in range(p, limit + 1, p):
            omega[n] += 1
            prime_sum[n] += p
        power = p
        while power <= limit:
            for n in range(power, limit + 1, power):
                big_omega[n] += 1
            power *= p
    return [n for n in range(1, limit + 1) if omega[n] + big_omega[n] == prime_sum[n]]


def check_finite_bounds(dictionary):
    checked = Counter()
    for t in range(21):
        cutoff = 2 ** t
        primes = small_primes(2 * t + 5)
        costs = [0]
        for p in primes:
            costs.append(costs[-1] + p - 1)
        for support in possible_supports(cutoff):
            size = len(support)
            initial = primes[:size]
            missing = len(set(initial).difference(support))
            budget = sum(p - 1 for p in support)
            assert costs[size + missing] + costs[size - missing] <= budget + costs[size]
            checked["exchange"] += 1
            actual = sum(n <= cutoff for n in dictionary[support])
            for d in range(1, (t + 1).bit_length() + 1):
                large = sum(p >= 2 ** (d + 1) for p in support)
                upper = (t + 1) ** (size - large) * comb((t - budget) // d, large)
                assert actual <= upper, (t, support, actual, upper)
                checked["upper"] += 1
            if 2 in support:
                d = (max(support) - 1).bit_length() - 1
                h = min(budget - 1, (t - budget) // d) if d else budget - 1
                lower = comb(h, size - 1)
                assert lower <= actual, (t, support, lower, actual)
                checked["lower"] += 1
    return checked


def main():
    # Final value of the published 10,000-term table. Hash one decimal value per line.
    cutoff = 44_060_112_556_875
    dictionary = {s: list(members_on(s, cutoff)) for s in possible_supports(cutoff)}
    values = sorted(n for members in dictionary.values() for n in members)
    assert len(values) == len(set(values)) == 10_000
    assert values[-1] == cutoff
    digest = sha256("".join(f"{n}\n" for n in values).encode("ascii")).hexdigest()
    assert digest == "54495ed18373a78d91f00625964e5017c83dc45c34cf9e4c1c58f6de9ac9826b"
    print(f"Matched all {len(values):,} published OEIS terms through {cutoff:,}.")
    limit = 2 ** 20
    small = [n for n in values if n <= limit]
    assert direct_sieve(limit) == small
    print(f"Independent sieve through {limit:,} matched all {len(small)} members.")
    checked = check_finite_bounds(dictionary)
    print(f"Verified {checked['upper']} upper bounds, {checked['lower']} lower bounds "
          f"and {checked['exchange']} prime-exchange bounds at integer cutoffs 0 through 20.")


if __name__ == "__main__":
    main()
