"""Certify the auxiliary prime polygons and the finite constants, using Python integers.

All coordinates are projective. A modular equality may be spurious. A modular
inequality certifies a genuine inequality. A failure stops the verifier.
"""
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations, permutations, product
from fractions import Fraction
from math import isqrt, prod
import argparse

def is_prime(n):
    return n > 1 and all(n % d != 0 for d in range(2, isqrt(n) + 1))

def factors(n):
    return [d for d in range(2, n + 1) if n % d == 0 and is_prime(d)]

def splitting_field(n, start):
    p = start - (start - 1) % n
    while p <= start or not is_prime(p):
        p += n
    for a in range(2, p):
        root = pow(a, (p - 1) // n, p)
        if pow(root, n, p) == 1 and all(pow(root, n // d, p) != 1 for d in factors(n)):
            return p, root
    raise ArithmeticError("No root of the requested order")

def field_data(n, start, chords):
    p, z = splitting_field(n, start)
    root = [pow(z, i, p) for i in range(n)]
    mid = [((root[j] + root[(j + 1) % n]) % p,
            (root[-j] + root[-j - 1]) % p) for j in range(n)]
    forms = []
    for i, j in chords:
        x, y = root[i], root[-i]
        u, v = mid[j]
        a, b, c = (2 * y - v) % p, (u - 2 * x) % p, (x * v - y * u) % p
        # Each line is normalized by its value at the vertex (1,1,1).
        inv = pow((a + b + c) % p, -1, p)
        forms.append((a * inv % p, b * inv % p, 2 * c * inv % p))
    return p, mid, forms

def expected(n, triple):
    u, v = triple[0]
    if all(3 * (i-u) % n == 0 and (i+j-u-v) % n == 0 for i,j in triple):
        return True
    axes = [t for t in triple if (2 * (t[0] - t[1]) - 1) % n == 0]
    if len(axes) == 3:
        return True
    if len(axes) != 1:
        return False
    axis = axes[0][0]
    (i, j), (k, l) = [t for t in triple if t != axes[0]]
    return (i + k - 2 * axis) % n == 0 and (j + l + 1 - 2 * axis) % n == 0

def check_polygon(n):
    if n < 3 or n % 2 == 0:
        raise ValueError(n)
    chords = [(i, j) for i in range(1, n) for j in range(n)
              if i not in (j, (j + 1) % n)]
    p, mid, forms = field_data(n, 1_000_000_000, chords)
    q, mid2, forms2 = field_data(n, 1_100_000_000, chords)
    # Rotation places the first vertex at 0. Reflection yields 1 <= j <= (n-1)/2.
    count = 0
    for j in range(1, (n - 1) // 2 + 1):
        u, v = mid[j]
        first = {}
        repeated = defaultdict(list)
        for t, (a, b, c) in enumerate(forms):
            if chords[t][1] == j:
                continue
            value = (a * u + b * v + c) % p
            if value in first:
                if value not in repeated:
                    repeated[value].append(first[value])
                repeated[value].append(t)
            else:
                first[value] = t
        u, v = mid2[j]
        for group in repeated.values():
            second = defaultdict(list)
            for t in group:
                a, b, c = forms2[t]
                second[(a * u + b * v + c) % q].append(t)
            for colliding in second.values():
                for r, s in combinations(colliding, 2):
                    x, y = chords[r], chords[s]
                    if x[0] == y[0] or x[1] == y[1]:
                        continue
                    if not expected(n, ((0, j), x, y)):
                        raise ArithmeticError((n, (0, j), x, y))
                    count += 1
    return (n, p, q, count)

def add(*xs):
    return tuple(map(sum, zip(*xs)))

def neg(x):
    return tuple(-v for v in x)

def determinant_support():
    zero = (0,) * 6
    e = [tuple(int(a == b) for b in range(6)) for a in range(6)]
    rows = []
    for x, y in [(zero, e[2]), (e[0], e[3]), (e[1], e[4])]:
        y1 = add(y, e[5])
        rows.append([[(2, neg(x)), (-1, neg(y)), (-1, neg(y1))],
                     [(-2, x), (1, y), (1, y1)],
                     [(1, add(x, neg(y))), (1, add(x, neg(y1))),
                      (-1, add(y, neg(x))), (-1, add(y1, neg(x)))]])
    result = defaultdict(int)
    for sigma in permutations(range(3)):
        sign = (-1) ** sum(sigma[i] > sigma[j] for i in range(3) for j in range(i + 1, 3))
        for terms in product(*(rows[i][k] for i, k in enumerate(sigma))):
            coeff, exps = zip(*terms)
            result[add(*exps)] += sign * prod(coeff)
    return {v: c for v, c in result.items() if c}

GRAM = ((72, 36, 26, 46, 36, 0), (36, 72, 26, 36, 46, 0),
        (26, 26, 43, 29, 29, -6), (46, 36, 29, 63, 39, -6),
        (36, 46, 29, 39, 63, -6), (0, 0, -6, -6, -6, 12))

def determinant(matrix):
    r = len(matrix)
    return sum((-1)**sum(s[i] > s[j] for i in range(r) for j in range(i+1,r))
               * prod(matrix[i][s[i]] for i in range(r)) for s in permutations(range(r)))

def principal(indices):
    return determinant([[GRAM[i][j] for j in indices] for i in indices])

def check_gram(support):
    pivots = [principal(range(r)) for r in range(1,7)]
    if pivots != [72, 3888, 118512, 3279088, 85803312, 840522240]:
        raise ArithmeticError("Unexpected Gram determinant")
    norm = max(sum(x[i]*GRAM[i][j]*x[j] for i in range(6) for j in range(6)) for x in support)
    if norm != 115:
        raise ArithmeticError("Unexpected Gram norm")
    bounds = [isqrt(max((4*norm)**r*principal(I)//pivots[-1]
                      for I in combinations(range(6),6-r))) for r in range(1,7)]
    if bounds != [6,28,117,455,1328,3357]:
        raise ArithmeticError("Unexpected integer minor bounds")
    opposite = [tuple(a-b for a,b in zip(x,y))
                for x in support for y in support if support[x] > 0 and support[y] < 0]
    radius = max(sum(v[i]*GRAM[i][j]*v[j] for i in range(6) for j in range(6)) for v in opposite)
    bounds = [isqrt(max(radius**r*principal(I)//pivots[-1]
                      for I in combinations(range(6),6-r))) for r in range(1,7)]
    if radius != 412 or bounds != [6,25,99,365,1008,2412]:
        raise ArithmeticError("Unexpected opposite-sign minor bounds")

def check_constants():
    support = determinant_support()
    diff_norm = max(sum((a-b)**2 for a, b in zip(x, y)) for x in support for y in support)
    if (len(support), sum(support.values()), diff_norm) != (144, 0, 32):
        raise ArithmeticError("Unexpected determinant support")
    check_gram(support)
    primes = [p for p in range(19, 228) if is_prime(p)]
    if prod(primes) <= 32768**18:
        raise ArithmeticError("Insufficient auxiliary prime product")
    def rough_density(h):
        return prod(Fraction(p-1,p) for p in range(2,h+1) if is_prime(p))
    density = 2 * (rough_density(2412) + Fraction(8,15) * rough_density(3357))
    if not Fraction(2173652318,10**10) < density < Fraction(2173652319,10**10):
        raise ArithmeticError("Unexpected density interval")
    return primes

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('orders', type=int, nargs='*')
    args = parser.parse_args()
    auxiliary = check_constants()
    orders = args.orders or [3, 5, 7, 11, 13, 17] + auxiliary
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for n, p, q, count in pool.map(check_polygon, orders):
            print(f'{n:3}  {p}  {q}  {count}', flush=True)
    print(f'PASS {len(orders)} polygon orders. Support 144, squared diameter 32, auxiliary product {prod(auxiliary)}.')
