"""Replay an integer certificate for least prime factors of OEIS A350340.

This file uses only the Python standard library. It accepts a gzip- or xz-compressed
stream of certificates, one JSON object per line. Every logarithmic bound is
computed using rational arithmetic.
"""

import argparse
import gzip
import json
import lzma
import math
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError(
        "Certificate verification requires Python assertions to be enabled."
    )

SCALE = 1 << 38


def log_ratio(z):
    """Enclose 2 atanh(z) for 0 <= z <= 1/3."""
    assert 0 <= z <= Fraction(1, 3)
    square = z * z
    power = z
    partial = Fraction(0)
    for j in range(19):
        partial += 2 * power / (2 * j + 1)
        power *= square
    return partial, partial + 2 * power / (39 * (1 - square))


LOG2 = log_ratio(Fraction(1, 3))


@lru_cache(maxsize=None)
def log_bounds(x):
    """Integer bounds for SCALE times the natural logarithm of x."""
    assert x >= 1
    h = x.bit_length() - 1
    y = 1 << h
    lo, hi = log_ratio(Fraction(x - y, x + y))
    return math.floor(SCALE * (h * LOG2[0] + lo)), math.ceil(SCALE * (h * LOG2[1] + hi))


def primes_through(cap):
    table = bytearray([1]) * (cap + 1)
    table[:2] = bytes(2)
    for p in range(2, math.isqrt(cap) + 1):
        if table[p]:
            table[p * p :: p] = bytes((cap - p * p) // p + 1)
    return [p for p in range(5, cap + 1) if table[p]]


class Instance:
    def __init__(self, n, cap, factors):
        assert n >= 2 and 5 <= cap and len(factors) == n
        self.n, self.cap = n, cap
        self.primes = primes_through(cap)
        self.index = {p: i for i, p in enumerate(self.primes)}
        assert factors == sorted(set(factors)) and all(p in self.index for p in factors)
        self.winner = self.index[factors[0]]
        self.lower = [log_bounds(p)[0] for p in self.primes]
        self.outside = log_bounds(cap + 1)[0]
        self.upper = sum(log_bounds(p)[1] for p in factors)
        self.neighbors = [set() for _ in self.primes]
        for i, p in enumerate(self.primes):
            for k in range(2, (cap + 1) // p + 1, 2):
                for q in (k * p - 1, k * p + 1):
                    if q in self.index:
                        j = self.index[q]
                        self.neighbors[i].add(j)
                        self.neighbors[j].add(i)
        chosen = {self.index[p] for p in factors}
        assert all(chosen.isdisjoint(self.neighbors[i]) for i in chosen)
        # Independent direct check of the original divisibility condition.
        product = math.prod(factors)
        assert all(math.gcd(q * q - 1, product) == 1 for q in factors)
        self.cliques = []
        for i, ns in enumerate(self.neighbors):
            for j in sorted(x for x in ns if i < x):
                self.cliques.append((i, j))
                self.cliques.extend(
                    (i, j, k) for k in sorted(ns & self.neighbors[j]) if k > j
                )

    def impossible(self, smaller, on, off):
        if on & off or len(on) > self.n:
            return True
        if smaller and not any(i < self.winner for i in on):
            return len(on) == self.n or all(i in off for i in range(self.winner))
        return False

    def lower_certificate(self, smaller, on, off, price):
        t, v, edges = price
        assert type(t) is int and t <= self.outside
        assert type(v) is int and v >= 0 and (smaller or v == 0)
        value = self.n * t + v
        coefs = [
            w - t - (v if i < self.winner else 0) for i, w in enumerate(self.lower)
        ]
        for j, z in edges:
            assert type(j) is int and 0 <= j < len(self.cliques)
            assert type(z) is int and z >= 0
            value -= z
            for i in self.cliques[j]:
                coefs[i] += z
        return value + sum(
            c if i in on else min(0, c) for i, c in enumerate(coefs) if i not in off
        )

    def replay(self, smaller, node, on, off):
        if node is None:
            assert self.impossible(smaller, on, off)
            return 1
        if node[0] == "L":
            assert self.lower_certificate(smaller, on, off, node[1]) > self.upper
            return 1
        tag, i, no, yes = node
        assert (
            tag == "B"
            and type(i) is int
            and 0 <= i < len(self.primes)
            and i not in on | off
        )
        return (
            1
            + self.replay(smaller, no, on, off | {i})
            + self.replay(smaller, yes, on | {i}, off | self.neighbors[i])
        )


def replay_row(row):
    instance = Instance(row["n"], row["cap"], row["factors"])
    nodes = instance.replay(False, row["absent"], set(), {instance.winner})
    nodes += instance.replay(True, row["smaller"], set(), set())
    return row["n"], instance.primes[instance.winner], nodes


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificates", type=Path)
    parser.add_argument(
        "--range",
        nargs=2,
        type=int,
        dest="expected",
        metavar=("FIRST", "LAST"),
        help="also require this exact inclusive index range",
    )
    args = parser.parse_args()
    open_file = lzma.open if args.certificates.suffix == ".xz" else gzip.open
    with open_file(args.certificates, "rt") as source:
        first = None
        previous = None
        count = nodes = 0
        for line in source:
            n, p, size = replay_row(json.loads(line))
            if first is None:
                first = n
            if previous is None or p != previous[1]:
                print(n, p)
            if previous is not None:
                if n != previous[0] + 1:
                    raise ValueError("nonconsecutive indices")
                if p < previous[1]:
                    print("Decrease at", previous[0], n)
            previous = (n, p)
            count += 1
            nodes += size
    if count == 0:
        raise ValueError("empty certificate")
    if args.expected and args.expected != [first, previous[0]]:
        raise ValueError("certificate range differs from --range")
    print(
        f"Verified {count} consecutive indices ({first} through {previous[0]}) and {nodes} proof-tree nodes."
    )


if __name__ == "__main__":
    main()
