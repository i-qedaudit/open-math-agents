"""Recompute the A292794 density certificate with pairwise CRT compatibility."""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import sys


def fibonacci_through(index):
    values = [0, 1]
    for _ in range(2, index + 1):
        values.append(values[-1] + values[-2])
    return values


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def index_family(t):
    if prime(t) or (t >= 4 and t & (t - 1) == 0):
        return True
    if t % 2 == 0:
        return t // 2 >= 5 and prime(t // 2)
    return any(t % p == 0 and p % 4 == (t // p) % 4 == 3
               and prime(p) and prime(t // p) for p in range(5, isqrt(t) + 1))


def included(fib, a, b):
    return fib[b] % fib[a] == 0 and (fib[b - 1] - fib[a - 1]) % fib[a] == 0


def maximal_indices(fib, cutoff):
    indices = range(3, cutoff + 1)
    for a in indices:
        period = 1 if a == 3 else 2 if a % 2 == 0 else 4
        for b in indices:
            rule = b % a == 0 and (b // a - 1) % period == 0
            assert included(fib, a, b) == rule, (a, b)
    basis = [b for b in indices if not any(included(fib, a, b) for a in range(3, b))]
    assert basis == [t for t in indices if index_family(t)]
    return basis


def components(indices, fib):
    remaining = set(indices)
    blocks = []
    while remaining:
        block = [min(remaining)]
        remaining.remove(block[0])
        for t in block:
            neighbors = sorted(u for u in remaining if gcd(fib[t], fib[u]) > 1)
            remaining.difference_update(neighbors)
            block.extend(neighbors)
        blocks.append(sorted(block))
    return blocks


def block_density(cells):
    """All intersections of congruences use the generalized CRT."""
    density = Fraction(1)
    for size in range(1, len(cells) + 1):
        for terms in combinations(cells, size):
            compatible = all((a - b) % gcd(m, n) == 0
                             for (m, a), (n, b) in combinations(terms, 2))
            if compatible:
                density += Fraction((-1) ** size, lcm(*(m for m, _ in terms)))
    return density


def cutoff_density(fib, blocks, multiple=1):
    masses = []
    for block in blocks:
        cells = []
        for t in block:
            modulus, residue = fib[t], fib[t - 1]
            factor = gcd(multiple, modulus)
            assert gcd(residue, modulus) == 1
            if factor == 1:
                cells.append((modulus, (residue * pow(multiple, -1, modulus)) % modulus))
        masses.append(block_density(cells))
    return prod(masses, start=Fraction(1))


def decimal(value):
    with localcontext() as context:
        context.prec = 42
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def compare_table(path, fib):
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    top = rows[-1][1]
    assert fib[-2] > top
    allowed = bytearray([1]) * (top + 1)
    for residue, modulus in zip(fib[2:-1], fib[3:]):
        if residue > top:
            break
        for x in range(residue, top + 1, modulus):
            allowed[x] = 0
    result = list(enumerate(x for x in range(top + 1) if allowed[x]))
    assert len(rows) == 10001 and rows == result
    print(f"Matched all {len(rows):,} OEIS rows, from (0, 0) to {rows[-1]}.")


def main():
    cutoff = 128
    fib = fibonacci_through(256)
    basis = maximal_indices(fib, 256)
    print("Checked every pair of indices from 3 through 256 and all maximal indices in that range.")
    active = [t for t in basis if t <= cutoff]
    blocks = components(active, fib)
    periods = [lcm(*(fib[t] for t in block)) for block in blocks]
    assert all(gcd(a, b) == 1 for a, b in combinations(periods, 2))
    assert len(active) == 55 and len(blocks) == 30 and max(map(len, blocks)) == 7
    print(f"Cutoff {cutoff} leaves {len(active)} maximal classes in {len(blocks)} coprime groups.")
    print(f"Their common period has {len(str(lcm(*periods)))} decimal digits.")
    upper = cutoff_density(fib, blocks)
    lower = upper - Fraction(6, fib[cutoff + 1])
    units = 10 ** 25
    digits = 2187158435254497946899712
    assert Fraction(digits, units) < lower < upper < Fraction(digits + 1, units)
    print(f"Lower estimate from the uniform error bound (rounded): {decimal(lower)}")
    print(f"Exact finite density (rounded): {decimal(upper)}")
    print(f"Certified truncation to 25 places: 0.{digits}")
    for n in (4, 8, 16, 32, 64):
        multiple = lcm(*fib[1:n + 1])
        p = next(q for q in range(n + 1, cutoff + 1) if prime(q))
        rejected = 1 - cutoff_density(fib, blocks, multiple)
        assert Fraction(1, fib[p]) <= rejected
        assert rejected + Fraction(3, fib[cutoff + 1]) <= Fraction(3, fib[p])
    print("Independently enclosed the relative rejected proportion for n = 4, 8, 16, 32 and 64.")
    if len(sys.argv) > 1:
        compare_table(Path(sys.argv[1]), fib)


if __name__ == "__main__":
    main()
