"""Independently check the 1,000 OEIS terms and the finite estimates using integers."""
from collections import defaultdict
from hashlib import sha256
from math import gcd
from pathlib import Path
import sys


LIMIT = 1000
TABLE_HASH = "f4afe38cc838d9de9270515997c4e2a74746bf599079f48adf2d1162d081dd57"


def length_rows():
    rows = [[1]]
    for n in range(1, LIMIT + 1):
        row = [0] * (n + 1)
        for k in range(1, n + 1):
            # Remove a one, or reduce all k parts by one when all parts exceed one.
            rest = rows[n - k]
            row[k] = rows[n - 1][k - 1] + (rest[k] if k < len(rest) else 0)
        rows.append(row)
    return rows


def product_coefficients(omit_two):
    counts = [1] + [0] * LIMIT
    for part in range(1, LIMIT + 1):
        if part == 2 and omit_two:
            continue
        for n in range(part, LIMIT + 1):
            counts[n] += counts[n - part]
    return counts


def enumerate_partitions(n, minimum=1):
    if n == 0:
        yield ()
    for part in range(minimum, n + 1):
        for tail in enumerate_partitions(n - part, part):
            yield (part, *tail)


def sieve():
    phi = list(range(LIMIT + 1))
    omega = [0] * (LIMIT + 1)
    for p in range(2, LIMIT + 1):
        if phi[p] == p:
            for n in range(p, LIMIT + 1, p):
                phi[n] -= phi[n] // p
                omega[n] += 1
    return phi, omega


def check(table=None):
    rows = length_rows()
    all_parts = product_coefficients(False)
    bases = product_coefficients(True)
    phi, omega = sieve()
    values = []
    for n in range(1, LIMIT + 1):
        assert sum(rows[n]) == all_parts[n]
        a = sum(v for length, v in enumerate(rows[n]) if gcd(length, n) == 1)
        values.append(a)
        if n >= 2:
            assert bases[n] == all_parts[n] - all_parts[n - 2]
            assert abs(n * a - phi[n] * all_parts[n]) <= n * (2 ** omega[n]) * bases[n]

    data = "".join(f"{n} {a}\n" for n, a in enumerate(values, 1)).encode()
    assert sha256(data).hexdigest() == TABLE_HASH
    if table:
        assert Path(table).read_bytes() == data
    print("Matched all 1,000 OEIS rows and checked the finite discrepancy for n = 2 through 1000.")

    for n in range(1, 25):
        fibers = defaultdict(list)
        direct = [0] * (n + 1)
        for parts in enumerate_partitions(n):
            direct[len(parts)] += 1
            fibers[tuple(k for k in parts if k > 2)].append(len(parts))
        assert direct == rows[n] and len(fibers) == bases[n]
        for core, lengths in fibers.items():
            residue = n - sum(core)
            start = len(core) + residue - residue // 2
            assert sorted(lengths) == list(range(start, start + residue // 2 + 1))
    print("Enumerated every partition and checked every fiber through n = 24.")

    tests = 0
    for n in range(1, 65):
        for q in range(1, 41):
            for shift in range(q):
                count = sum(v for length, v in enumerate(rows[n]) if gcd(shift + length, q) == 1)
                assert abs(q * count - phi[q] * all_parts[n]) <= q * (2 ** omega[q]) * bases[n]
                tests += 1
    print(f"Verified the shifted discrepancy at {tests:,} triples (n, q, shift).")


if __name__ == "__main__":
    check(sys.argv[1] if len(sys.argv) > 1 else None)
