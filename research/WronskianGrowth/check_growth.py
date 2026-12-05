"""Independent finite checks for the growth formula of OEIS A392714."""

import argparse
from itertools import accumulate
from math import cos, exp, factorial, floor, fsum, isclose, lgamma, log, pi, prod, sin
from pathlib import Path
from random import Random
from urllib.request import Request, urlopen


def grid(n):
    h = 2*n + 1
    delta = pi/h
    nodes = [-cos(j*delta)/sin(j*delta) for j in range(1, h)]
    gaps = [sin(delta)/(sin(j*delta)*sin((j+1)*delta)) for j in range(1, h-1)]
    return nodes, gaps


def log_capacity(n):
    h = 2*n + 1
    return h*log(h)/2 - n*h*log(2*sin(pi/h))


def log_ratio(gaps, n):
    points = list(accumulate(gaps, initial=0.0))
    return (fsum(log(b-a) for j, b in enumerate(points) for a in points[:j])
            - n*fsum(map(log, gaps)))


def permanent_integer(n):
    """Ryser's inclusion-exclusion, with Gray-code updates to integer row sums."""
    m = 2*n-1
    intervals = [(i, j) for i in range(m) for j in range(i+1, m+1)]
    N = len(intervals)
    columns = [[a for a, (i, j) in enumerate(intervals) if i <= r < j]
               for r in range(m) for _ in range(n)]
    row_sums = [0]*N
    result = previous = 0
    for k in range(1, 1 << N):
        mask = k ^ (k >> 1)
        bit = mask ^ previous
        delta = 1 if mask & bit else -1
        for row in columns[bit.bit_length()-1]:
            row_sums[row] += delta
        result += (-1 if (N-mask.bit_count()) % 2 else 1)*prod(row_sums)
        previous = mask
    return result


def check_grid(n):
    nodes, gaps = grid(n)
    m = len(gaps)
    increments = [0.0]*(m+1)
    mass = 0.0
    for i in range(m):
        for j in range(i+1, m+1):
            denom = nodes[j]-nodes[i]
            increments[i] += 1/denom
            increments[j] -= 1/denom
            max_gap = max(gaps[i], gaps[j-1])
            assert isclose(max_gap, max(gaps[i:j]), rel_tol=1e-12)
            max_prob = max_gap/denom
            # The indices in the manuscript run from 1 to m+1.
            depth = min(i+1, m+1-j, j-i)
            assert max_prob <= pi*pi/depth + 1e-12
            mass += max_prob
    for r, cut in enumerate(accumulate(increments[:-1])):
        assert isclose(gaps[r]*cut, n, rel_tol=2e-11, abs_tol=1e-10)
    assert mass <= 3*pi*pi*(m+2)*(1+log(m+2))
    value = log_capacity(n)
    assert isclose(log_ratio(gaps, n), value, rel_tol=5e-12, abs_tol=1e-9)
    rng = Random(n)
    for _ in range(4):
        sample = [t*exp(rng.uniform(-1, 1)) for t in gaps]
        assert log_ratio(sample, n) >= value-1e-8


def bounds(n):
    m, h = 2*n-1, 2*n+1
    N = m*n
    nodes, gaps = grid(n)
    superfactorial = fsum(lgamma(j+1) for j in range(2*n))
    base = N*log(n) + log_capacity(n)-superfactorial
    upper = []
    for i in range(m):
        for j in range(i+1, h-1):
            maximum = max(gaps[i], gaps[j-1])/(nodes[j]-nodes[i])
            # Round down at floating-point ties. Any smaller integer is admissible.
            k = max(n, min(N, floor((n/maximum)*(1-1e-12))))
            upper.append(lgamma(k+1)/k-log(k))
    return base+lgamma(N+1)-N*log(N), base+fsum(upper), base-N


def expansion(n):
    return (2*n*n*log(n)+(1-2*log(2*pi))*n*n
            +n*log(n)+(2-2*log(pi))*n)


def read_table(data):
    return {int(fields[0]): int(fields[1])
            for line in data.splitlines() if (fields := line.split()) and fields[0].isdigit()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--oeis-table", type=Path)
    inputs.add_argument("--fetch-oeis", action="store_true")
    args = parser.parse_args()
    table = {1: 1, 2: 2, 3: 90, 4: 586656, 5: 1915103977500}
    if args.fetch_oeis:
        request = Request("https://oeis.org/A392714/b392714.txt",
                          headers={"User-Agent": "WronskianGrowth/1.0"})
        with urlopen(request, timeout=30) as source:
            table = read_table(source.read().decode())
    if args.oeis_table:
        table = read_table(args.oeis_table.read_text())
    assert set(range(1, 6)) <= table.keys()
    for n in range(1, 4):
        assert permanent_integer(n) == table[n]*prod(factorial(j) for j in range(2*n))
    print("Exact unweighted permanents match the Wronskian constants at orders 1 to 3.")
    for n in [1, 2, 3, 5, 10, 21, 50, 100]:
        check_grid(n)
    print("Checked column balance, the capacity, perturbations and row maxima through sample order 100.")
    for n, c in table.items():
        lower, upper, base = bounds(n)
        assert lower-1e-8 <= log(c) <= upper+1e-8, n
        h, N = 2*n+1, n*(2*n-1)
        bound = 6*pi*pi*h/n*(1+log(N))*(1+log(h))
        assert 1-1e-8 <= log(c)-base <= bound+1e-8, n
        if n in (1, 5, 10, 15, 20, 21):
            print(f"n={n:2d}   log c - expansion = {log(c)-expansion(n):9.5f}"
                  f"   log permanent + N = {log(c)-base:8.5f}")
    print(f"Both finite permanent bounds contain all {len(table)} supplied sequence values.")
    print(f"Quadratic constant b = {2*log(2*pi)-1:.12f}")


if __name__ == "__main__":
    main()
