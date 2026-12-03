"""Compute exact records of OEIS A381927 up to an inclusive bound.

Usage: python3 A381927_records.py UPPER_BOUND SMALLEST_THRESHOLD
Only the Python standard library is used.
"""

import argparse
import math
from collections import defaultdict


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def possible_counts(bound):
    """Least integer with each attainable divisor count through the bound."""
    primes = primes_through(200)
    counts = {}

    def visit(index, number, count, maximum_exponent):
        counts[count] = min(counts.get(count, bound + 1), number)
        p = primes[index]
        for exponent in range(1, maximum_exponent + 1):
            number *= p
            if number > bound:
                break
            visit(index + 1, number, count * (exponent + 1), exponent)

    visit(0, 1, 1, bound.bit_length())
    return counts


def factor_using(number, primes):
    """Every prime divisor of the input is in primes."""
    factors = []
    for p in primes:
        if p * p > number:
            break
        if number % p:
            continue
        exponent = 0
        while number % p == 0:
            number //= p
            exponent += 1
        factors.append((p, exponent))
    if number > 1:
        factors.append((number, 1))
    return factors


def least_completion(base, mandatory, target, bound, divisors, primes):
    """Least multiple of base through bound with divisor count target."""
    excluded = {p for p, _ in mandatory}
    available = (p for p in primes if p not in excluded)
    free = [next(available) for _ in range(bound.bit_length() + 1)]
    best = bound + 1

    def optional(index, remaining, max_exponent, value):
        nonlocal best
        if remaining == 1:
            best = min(best, value)
            return
        p = free[index]
        for f in divisors[remaining]:
            if f - 1 > max_exponent:
                break
            candidate = value * p ** (f - 1)
            if candidate >= best:
                break
            optional(index + 1, remaining // f, f - 1, candidate)

    def required(index, remaining, value):
        if index == len(mandatory):
            optional(0, remaining, bound.bit_length(), value)
            return
        p, lower = mandatory[index]
        for f in divisors[remaining]:
            if f < lower + 1:
                continue
            extra = f - 1 - lower
            if extra > bound.bit_length():
                break
            candidate = value * p**extra
            if candidate >= best:
                break
            required(index + 1, remaining // f, candidate)

    required(0, target, base)
    return best


def records(bound, threshold):
    possible = possible_counts(bound)
    maximum_count = max(possible)
    primes = primes_through(max(2000, maximum_count))
    sigma = [0] * (maximum_count + 1)
    for d in range(1, maximum_count + 1):
        for multiple in range(d, maximum_count + 1, d):
            sigma[multiple] += d
    fibers = defaultdict(list)
    for d in range(1, maximum_count + 1):
        if sigma[d] in possible:
            fibers[sigma[d]].append(d)
    factors = defaultdict(list)
    for f in range(2, maximum_count + 1):
        for multiple in range(f, maximum_count + 1, f):
            factors[multiple].append(f)

    winners = {}
    for target, candidates in sorted(fibers.items()):
        if len(candidates) < threshold:
            continue
        states = {1: possible[target]}
        seen = {1}
        for i, d in enumerate(candidates):
            for base in list(states):
                extended = math.lcm(base, d)
                if extended > bound or extended in seen:
                    continue
                seen.add(extended)
                mandatory = factor_using(extended, primes)
                if math.prod(e + 1 for _, e in mandatory) > target:
                    continue
                least = least_completion(
                    extended, mandatory[::-1], target, bound, factors, primes
                )
                if least <= bound:
                    states[extended] = least
            unprocessed = len(candidates) - i - 1
            if unprocessed < threshold:
                states = {
                    base: least for base, least in states.items()
                    if sum(base % h == 0 for h in candidates[: i + 1])
                    + unprocessed >= threshold
                }
        for k in set(states.values()):
            witnesses = [d for d in candidates if k % d == 0]
            for n in range(threshold, len(witnesses) + 1):
                if n not in winners or k < winners[n][0]:
                    winners[n] = (k, target, witnesses)
    return winners


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("threshold", type=int)
    args = parser.parse_args()
    if not 1 <= args.bound <= 10**15 or args.threshold < 1:
        parser.error("use a positive bound at most 10^15 and a positive threshold")
    for n, (k, t, ds) in sorted(records(args.bound, args.threshold).items()):
        print(n, k, t, len(ds), *ds)
