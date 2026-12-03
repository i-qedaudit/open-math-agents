"""Independent counts of regular base-five cycles from ordinary positional subtraction."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, isqrt


@cache
def prime_divisors(n):
    return tuple(p for p in range(2, n + 1) if n % p == 0 and
                 all(p % d for d in range(2, isqrt(p) + 1)))


@cache
def proper_cycles(q):
    """Cycle counts for reduced mass q, grouped by least period."""
    assert q >= 7 and q % 2
    phi, jordan = q, q * q
    for p in prime_divisors(q):
        phi -= phi // p
        jordan -= jordan // (p * p)
    total = (jordan - 6 * phi) // 12
    sigma, residue = 1, 2
    while residue not in (1, q - 1):
        sigma += 1
        residue = 2 * residue % q
    halves = phi // 2 if sigma % 2 == 0 and residue == 1 else 0
    thirds = 0
    if sigma % 3 == 0:
        cubic = pow(2, sigma // 3, q)
        if residue != 1:
            cubic = -cubic
        if (cubic * cubic + cubic + 1) % q == 0:
            thirds = phi // 6
    counts = Counter()
    for divisor, size in ((1, total-halves-thirds), (2, halves), (3, thirds)):
        if size:
            length = sigma // divisor
            assert sigma % divisor == 0 and size % length == 0
            counts[length] += size // length
    return counts


def regular_cycles(n):
    counts = Counter()
    for offset in range(1, (n - 7) // 2 + 1):
        mass = n - 2 * offset
        for q in range(7, mass + 1, 2):
            if mass % q == 0:
                counts.update(proper_cycles(q))
    return counts


def digit_step(word):
    """Subtract the increasing arrangement from the decreasing one using individual places."""
    ordered = sorted(word)
    borrow = 0
    output = []
    for lo, hi in zip(ordered, reversed(ordered)):
        borrow, digit = divmod(lo - hi + borrow, 5)
        output.append(digit)
    assert borrow == 0
    return tuple(reversed(output))


def check_width(n):
    def successor(h):
        word = [d for d, multiplicity in enumerate(h) for _ in range(multiplicity)]
        out = digit_step(word)
        return tuple(out.count(d) for d in range(5))

    seen = set()
    regular = Counter()
    for cuts in combinations(range(n + 4), 4):
        c0, c1, c2, c3 = cuts
        key = (c0, c1-c0-1, c2-c1-1, c3-c2-1, n+3-c3)
        if key in seen:
            continue
        path, index = [], {}
        while key not in seen and key not in index:
            index[key] = len(path)
            path.append(key)
            key = successor(key)
        if key in index:
            cycle = path[index[key]:]
            if all(min(k) > 0 and k[4] > k[0] for k in cycle):
                regular[len(cycle)] += 1
                for s, a, b, a2, top in cycle:
                    c = top - s
                    assert a2 == a
                    d = gcd(gcd(a, b), c)
                    a, b, c = a // d, b // d, c // d
                    assert a >= 2 and b >= 2 and b % 2 == 0 and c % 2 == 1
                    assert a % 2 == 0 or a > c
        seen.update(path)
    assert regular == regular_cycles(n), (n, regular, regular_cycles(n))
    return len(seen)


def check_triangles(q):
    def successor(arcs):
        residues = [2 * a % q for a in arcs]
        if sum(residues) == 2 * q:
            residues = [q-a for a in residues]
        assert sum(residues) == q
        return tuple(sorted(residues))

    states = {(u, v, q-u-v) for u in range(1, q // 3 + 1)
              for v in range(u+1, (q-u-1) // 2 + 1) if gcd(gcd(u, v), q) == 1}
    size = len(states)
    counts = Counter()
    while states:
        start = next(iter(states))
        arcs = start
        length = 0
        while arcs in states:
            states.remove(arcs)
            length += 1
            arcs = successor(arcs)
        assert arcs == start
        counts[length] += 1
    assert counts == proper_cycles(q), (q, counts, proper_cycles(q))
    return size


def check_periods():
    for k in range(3, 13):
        m = 2 ** k + 1
        q = 2 ** (k - 2)
        rows = [(2**i, 2**i, m-3*2**i) for i in range(1, k-1)]
        rows += [(2*q-1, 2, 1), (2, m-5, 1)]
        assert len(set(rows)) == k
        words = []
        for a, b, c in rows:
            hist = (1, a, b, a, c+1)
            words.append(digit_step([d for d, n in enumerate(hist) for _ in range(n)]))
        for i, word in enumerate(words):
            assert word[0] == 4 and len(word) == 2**k+3
            assert digit_step(word) == words[(i+1) % k]
        assert len(set(words)) == k


if __name__ == "__main__":
    histograms = sum(check_width(n) for n in range(2, 42))
    print(f"Literal subtraction checked all {histograms:,} histograms at widths 2 through 41.")
    proper = sum(check_triangles(q) for q in range(7, 402, 2))
    print(f"Independent triangle enumeration matched all {proper:,} proper states at odd masses through 401.")
    check_periods()
    print("Literal base-five words verify the period family at periods 3 through 12.")
