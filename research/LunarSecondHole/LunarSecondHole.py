"""Exact series and certified dyadic limits for binary lunar divisors. Standard library only."""
from collections import Counter
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction


def sumset(a, b):
    bits = 0
    while b:
        low = b & -b
        bits |= a << (low.bit_length() - 1)
        b -= low
    return bits


def exhaustive(n, hole):
    """All possible pairs of supports, retaining each divisor once in its degree class."""
    target = (1 << n) - 1
    if hole is not None:
        target ^= 1 << hole
    rows = Counter()
    for m in range(n):
        divisors = set()
        for a in range(1 << (n - m - 1), 1 << (n - m)):
            if not a & 1 or a & ~target:
                continue
            for b in range(1 << m, 1 << (m + 1)):
                if b & 1 and not b & ~target and sumset(a, b) == target:
                    divisors.add(a)
                    break
        rows[m] = len(divisors)
    return rows


def largest_cofactor_counts(n):
    """Count every second-hole support directly by testing its largest admissible cofactor."""
    target = (1 << n) - 5
    counts = [0] * n
    for degree in range(n):
        m = n - degree - 1
        candidates = (1,) if degree == 0 else range((1 << degree) + 1, 1 << (degree + 1), 2)
        for divisor in candidates:
            if divisor & 4:
                continue
            forbidden = 4 | (2 if divisor & 2 else 0)
            cofactor = ((1 << (m + 1)) - 1) & ~forbidden
            if sumset(divisor, cofactor) == target:
                counts[m] += 1
    return counts


def rational(n, numerator, denominator):
    """Coefficient at z^n; sparse integer polynomials, unit constant denominator."""
    if n < 0:
        return 0
    assert denominator[0] == 1
    coefficients = []
    tail = sorted((i, c) for i, c in denominator.items() if i and c)
    for j in range(n + 1):
        value = numerator.get(j, 0)
        for i, c in tail:
            if i > j:
                break
            value -= c * coefficients[j-i]
        coefficients.append(value)
    return coefficients[-1]


def denominator(m, defect):
    # 1-2z+z^(m-1) Q(z)
    out = Counter({0: 1, 1: -2})
    for i, c in defect.items():
        out[m-1+i] += c
    return out


def second(n, m):
    """Number of divisors of 2^n-5 with cofactor degree m, for n>=4."""
    h = n-m-1
    if m == 0:
        return 1
    if m == 1:
        return rational(h, {3: 1}, {0: 1, 1: -1, 2: -1})
    if m == 2:
        return 0
    if m == 3:
        # m-1=2 can itself trigger another mandatory suffix.
        a = rational(h, {0: 1, 1: -1, 2: -1}, {0: 1, 1: -1, 2: -1, 4: -1, 5: -1})
        b = rational(h, {1: 1, 2: -1, 3: -1, 4: 1},
                     {0: 1, 1: -1, 2: -1, 3: 1, 4: -1, 5: -1, 6: -1, 7: 1, 8: 1})
        return a+b
    a = rational(h, {0: 1, 1: -2, 3: 1}, denominator(m, {0: 1, 1: -1, 2: -1, 4: 1, 5: 1}))
    b = rational(h, {1: 1, 2: -2, 3: 1}, denominator(m, {0: 1, 2: -2, 3: 1, 5: 1}))
    return a+b


def counts(n, m, hole):
    h = n-m-1
    if hole is None:
        return rational(h, {0: 1, 1: -1}, denominator(m, {3: 1}))
    if hole == 1:
        if m == 0:
            return 1
        if m == 1:
            return 0
        return rational(h, {0: 1, 1: -2, 2: 1}, denominator(m, {1: 1, 2: -1, 4: 1}))
    return second(n, m)


DOWN = Context(prec=75, rounding=ROUND_FLOOR)
UP = Context(prec=75, rounding=ROUND_CEILING)
ONE = Decimal(1)


def dyadic(k):
    v = (1 << abs(k))
    return Decimal(v) if k >= 0 else DOWN.divide(ONE, Decimal(v))


def profile(q):
    """Outward bounds on H(q). For these integer arguments every dyadic t here is exact."""
    assert 1 <= q <= 63
    lo = Decimal(0)
    hi = Decimal(0)
    for k in range(-62, 8):
        t = DOWN.multiply(Decimal(q), dyadic(k))
        assert t == UP.multiply(Decimal(q), dyadic(k))
        ex = DOWN.exp(t.copy_negate())  # Decimal.exp is correctly rounded to nearest.
        lo = DOWN.add(lo, DOWN.multiply(t, DOWN.next_minus(ex)))
        hi = UP.add(hi, UP.multiply(t, UP.next_plus(ex)))
    hi = UP.add(hi, UP.multiply(Decimal(q), dyadic(-62)))
    # For t>=256, t*exp(-t)<=exp(-t/2); successive terms of this upper bound
    # decrease by a factor <=1/2. exp(-128)<2^-128 since e>2.
    hi = UP.add(hi, UP.divide(Decimal(2), Decimal(1 << 128)))
    return lo, hi


def ratios(q):
    base = profile(q)
    one = profile(5*q)
    a, b = profile(11*q), profile(21*q)
    first = (DOWN.divide(one[0], UP.multiply(Decimal(5), base[1])),
             UP.divide(one[1], DOWN.multiply(Decimal(5), base[0])))
    sec = (DOWN.divide(DOWN.add(DOWN.divide(a[0], Decimal(11)), DOWN.divide(b[0], Decimal(21))), base[1]),
           UP.divide(UP.add(UP.divide(a[1], Decimal(11)), UP.divide(b[1], Decimal(21))), base[0]))
    return first, sec


def bracket(interval, places=13):
    quantum = Decimal((0, (1,), -places))
    return f'[{DOWN.quantize(interval[0], quantum)}, {UP.quantize(interval[1], quantum)}]'


def main():
    for n in range(4, 17):
        for hole in (None, 1, 2):
            expected = exhaustive(n, hole)
            for m in range(n):
                assert counts(n, m, hole) == expected[m], (n, m, hole, expected[m], counts(n,m,hole))
    print('All divisor-degree classes agree with exhaustive support-pair enumeration for 4 <= n <= 16.')
    for n in range(17, 23):
        assert largest_cofactor_counts(n) == [second(n, m) for m in range(n)]
    print('Second-hole degree classes also agree with the largest-cofactor test for 17 <= n <= 22.')
    print('Second hole, n=4..24:', [sum(second(n, m) for m in range(n)) for n in range(4, 25)])
    for q in range(8, 17):
        lower, upper = profile(q)
        assert Decimal('1.44') < lower <= upper < Decimal('1.45')
    print('All nine integer grid points 8..16 satisfy 1.44 < H(q) < 1.45.')
    residues = [ratios(q) for q in (1, 3)]
    for j, hole in enumerate((1, 2)):
        a, b = (pair[j] for pair in residues)
        assert a[1] < b[0] or b[1] < a[0]
        for q, interval in ((1, a), (3, b)):
            print(f'Hole {hole}, n={q}*2^j, limiting ratio:', bracket(interval))
    for n in (128, 256, 384, 512):
        sums = [sum(counts(n, m, d) for m in range(n)) for d in (None, 1, 2)]
        print(f'n={n}: ratios {float(Fraction(sums[1], sums[0])):.11f}, {float(Fraction(sums[2], sums[0])):.11f}')


if __name__ == '__main__':
    main()
