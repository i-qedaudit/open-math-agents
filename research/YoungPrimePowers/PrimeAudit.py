"""Check every odd prime below the previously proved large-prime cutoff."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import argparse
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    primes = [p for p in range(3, 2413, 2) if all(p % d for d in range(2, isqrt(p) + 1))]

    def run(p):
        out = subprocess.check_output([str(args.binary.resolve()), str(p)], text=True).strip()
        fields = list(map(int, out.split()))
        if len(fields) != 4 or fields[:2] != [p, 120]:
            raise ArithmeticError(f"Incomplete audit at {p}")
        return fields

    with ThreadPoolExecutor(args.jobs) as pool:
        counts = list(pool.map(run, primes))
    print(
        "Independent prime-field search:",
        len(counts),
        "odd primes from",
        primes[0],
        "through",
        primes[-1],
    )
    print("Prime-field subspaces examined:", sum(c[2] for c in counts))
    print("Prime-field line checks:", sum(c[3] for c in counts))

    def odd_density(bound):
        return prod(Fraction(p - 1, p) for p in primes if p <= bound)

    density = odd_density(47) + odd_density(100) * sum(
        Fraction(1, p - 1) for p in primes if p <= 47
    )
    if not Fraction(6217283935, 10**10) < density < Fraction(6217283936, 10**10):
        raise ArithmeticError("Density enclosure failed")
    auxiliary = 32771
    if not all(auxiliary % d for d in range(2, isqrt(auxiliary) + 1)):
        raise ArithmeticError("The auxiliary characteristic is composite")
    bound = auxiliary * 3357 * prod(p for p in primes if p <= 144)
    print("Relative density enclosed between 0.6217283935 and 0.6217283936.")
    print("Universal sufficient incidence test has upper order bound", bound)


if __name__ == "__main__":
    main()
