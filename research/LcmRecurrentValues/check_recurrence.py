"""Finite cross-checks of the literal LCM recurrence and the exact prime schedules."""
import argparse
from collections import Counter
from math import gcd, isqrt, lcm
from pathlib import Path


def factorizations(limit):
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if least[multiple] == multiple:
                    least[multiple] = p
    factors = [{} for _ in range(limit + 1)]
    for n in range(2, limit + 1):
        p = least[n]
        factors[n] = factors[n // p].copy()
        factors[n][p] = factors[n].get(p, 0) + 1
    return factors


def literal(coefficient, seed, limit):
    term = seed
    for n in range(2, limit + 1):
        following = coefficient * term + lcm(term, n)
        ratio, remainder = divmod(following, term)
        quotient = ratio - coefficient
        assert remainder == 0 and quotient == n // gcd(n, term)
        yield quotient
        term = following


def valuation_trajectory(coefficient, seed, limit, factors):
    valuations = Counter(factors[seed])
    for n in range(2, limit + 1):
        quotient = 1
        for p, exponent in factors[n].items():
            quotient *= p ** max(0, exponent - valuations[p])
        valuations.update(factors[coefficient + quotient])
        yield quotient


def schedule(coefficient, seed, limit, factors):
    if coefficient == 0:
        primes = [p for p in range(2, limit + 1) if factors[p] == {p: 1}]
    else:
        primes = factors[coefficient]
    expected = {}
    for p in primes:
        period = factors[coefficient + p][p]
        n = p ** (factors[seed].get(p, 0) + 1)
        step = p ** period
        while n <= limit:
            assert n not in expected
            expected[n] = p
            n *= step
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oeis_table", nargs="?", type=Path, help="optional OEIS b135508.txt")
    table = parser.parse_args().oeis_table
    limit, direct_limit = 10000, 1000
    coefficients = [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 30]
    seeds = [1, 2, 3, 5, 6, 8, 12, 25]
    factors = factorizations(limit + max(coefficients))
    examples = {}
    compared = 0
    checked = 0
    for coefficient in coefficients:
        for seed in seeds:
            values = list(valuation_trajectory(coefficient, seed, limit, factors))
            direct = list(literal(coefficient, seed, direct_limit))
            assert direct == values[:direct_limit - 1], (coefficient, seed)
            compared += len(direct)
            predicted = schedule(coefficient, seed, limit, factors)
            for n, quotient in enumerate(values, 2):
                prime = predicted.get(n)
                if prime is None:
                    assert gcd(quotient, coefficient) == 1, (coefficient, seed, n)
                else:
                    assert quotient == prime, (coefficient, seed, n, prime, quotient)
                checked += 1
            if (coefficient, seed) in {(2, 1), (2, 2), (6, 1)}:
                examples[coefficient, seed] = values

    two, shifted, six = examples[2, 1], examples[2, 2], examples[6, 1]
    oeis_indices = [n - 1 for n, quotient in enumerate(two, 2) if quotient == 2]
    assert oeis_indices == [1, 7, 31, 127, 511, 2047, 8191]
    for exponent in range(1, limit.bit_length()):
        n = 2 ** exponent
        assert (two[n - 2], six[n - 2]) == (1 + (exponent % 2), 1 + (exponent % 3 == 1))
        assert (two[n - 2], shifted[n - 2]) == (1 + (exponent % 2), 1 + (exponent % 2 == 0))
    pairs = set(zip(two, six))
    predicted_pairs = {(1, 1), (1, 2), (1, 3), (2, 1), (2, 2)}
    assert predicted_pairs <= pairs
    print(f"Compared {compared:,} successive quotients with the literal integer recurrence.")
    print(f"Checked {checked:,} inputs through n = {limit:,} across {len(coefficients) * len(seeds)} trajectories.")
    print("The seven OEIS positions of 2 through this bound are", ", ".join(map(str, oeis_indices)) + ".")
    print("The paired power schedules agree and all five predicted example pairs occur.")

    if table is not None:
        rows = [line.split() for line in table.read_text().splitlines()
                if line.strip() and not line.lstrip().startswith("#")]
        expected = [(int(index), int(value)) for index, value in rows]
        actual = list(enumerate(valuation_trajectory(2, 1, limit + 1, factors), 1))
        assert expected == actual
        print(f"Matched all {len(actual):,} published values and indices in OEIS A135508.")


if __name__ == "__main__":
    main()
