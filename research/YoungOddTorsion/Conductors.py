"""Enumerate parameter orders by their degrees over a cyclotomic offset field."""

from functools import cache
from math import gcd, lcm

from BalancedMedians import divisors, factors
from FactorLines import orders, phi


@cache
def relative_orders(den, span, cutoff):
    """All allowed n satisfying phi(lcm(n,den)) <= span * phi(den)."""
    smooth = [1]
    for prime in factors(den):
        previous = smooth.copy()
        power = prime
        while power <= span:
            smooth.extend(a * power for a in previous if a * power <= span)
            power *= prime

    choices = set()
    for multiplier in smooth:
        for k in orders(cutoff, span // multiplier):
            if gcd(k, den) == 1:
                common_order = den * multiplier * k
                choices.update(n for n in divisors(common_order) if lcm(n, den) == common_order)
    return tuple(sorted(choices))


SMALL_LIMIT = 13 * 31


@cache
def prior_family(n):
    """Published mixed orders and the separately checked 17-rough family."""
    primes = factors(n)
    return len(primes) <= 1 or min(primes) >= 17 or sum(p <= 100 for p in primes) <= 1


@cache
def covered_order(n):
    return (n <= SMALL_LIMIT and gcd(n, 30) == 1) or prior_family(n)


@cache
def residual_orders(den, span, step, cutoff):
    return tuple(
        n
        for n in relative_orders(den, span, cutoff)
        if not covered_order(lcm(n, den)) and gcd(n // gcd(n, den), step) == 1
    )


def parameter_records(den, span, cutoff):
    """One unit in each conjugacy class over the offset field."""
    for n in relative_orders(den, span, cutoff):
        total = lcm(n, den)
        if covered_order(total):
            continue
        shared = gcd(n, den)
        seen = set()
        cost = phi(total) // phi(den)
        for unit in range(n):
            residue = unit % shared
            if residue in seen or gcd(n, unit) != 1:
                continue
            seen.add(residue)
            yield den, cost, n, unit
            if len(seen) == phi(shared):
                break
        if len(seen) != phi(shared):
            raise ArithmeticError("Missing relative Galois orbit")
