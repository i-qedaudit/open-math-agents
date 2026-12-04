"""Enclose the real pole count of the Jacobi continued fraction by finite Sturm computations."""
from dataclasses import dataclass
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from itertools import combinations
from math import comb, log, log1p



def interval_at(numerator, denominator, extra=0, precision=70):
    """Return a cutoff and lower and upper bounds for the negative index."""
    if not 0 < numerator < denominator or extra < 0:
        raise ValueError("expected 0 < s < 1 and a nonnegative tail extension")
    down = Context(prec=precision, rounding=ROUND_FLOOR)
    up = Context(prec=precision, rounding=ROUND_CEILING)

    @dataclass(frozen=True)
    class Box:
        lo: Decimal
        hi: Decimal

        def __add__(self, rhs):
            return Box(down.add(self.lo, rhs.lo), up.add(self.hi, rhs.hi))

        def __sub__(self, rhs):
            return Box(down.subtract(self.lo, rhs.hi), up.subtract(self.hi, rhs.lo))

        def __mul__(self, rhs):
            if min(self.lo, rhs.lo) >= 0:
                return Box(down.multiply(self.lo, rhs.lo), up.multiply(self.hi, rhs.hi))
            pairs = [(a, b) for a in (self.lo, self.hi) for b in (rhs.lo, rhs.hi)]
            return Box(min(down.multiply(a, b) for a, b in pairs),
                       max(up.multiply(a, b) for a, b in pairs))

        def reciprocal(self):
            if self.lo <= 0 <= self.hi:
                raise ArithmeticError("ambiguous Sturm pivot")
            return Box(down.divide(Decimal(1), self.hi), up.divide(Decimal(1), self.lo))

        def negative(self):
            if self.hi < 0:
                return True
            if self.lo > 0:
                return False
            raise ArithmeticError("unresolved Sturm sign")

    def point(n):
        return Box(Decimal(n), Decimal(n))

    one, two = point(1), point(2)
    s = point(numerator) * point(denominator).reciprocal()
    q = s*s
    step = q.reciprocal()
    total = s + s.reciprocal()
    potential = (one-q)*(one-q)*step
    boundary = step - s.reciprocal() - one
    piv = None
    negatives = 0
    j = 0
    cut = None
    while True:
        diagonal = boundary if j == 0 else potential - total
        if cut is None and j > 0 and diagonal.lo >= 4:
            cut = j + extra
        if j == cut:
            break
        if piv is not None:
            negatives += piv.negative()
            piv = diagonal - piv.reciprocal()
        else:
            piv = diagonal
        j += 1
        potential = potential*step
    # The rest starts at a diagonal >=4, increases thereafter, and has off-diagonals -1.
    # Its finite sections are >=2I. Its Schur correction lies between zero and 1/2.
    lower = negatives + piv.negative()
    upper = negatives + (piv - two.reciprocal()).negative()
    assert lower <= upper
    return j, lower, upper


def exact_small(power):
    s = Fraction(2**power-1, 2**power)
    q = s*s
    potential = (1-q)**2/q
    piv = None
    count = j = 0
    while True:
        d = 1/q - 1/s - 1 if j == 0 else potential-s-1/s
        if j > 0 and d >= 4:
            break
        if piv is None:
            piv = d
        else:
            assert piv != 0
            count += piv < 0
            piv = d-1/piv
        j += 1
        potential /= q
    return j, count+(piv < 0), count+(piv < Fraction(1,2))


def pole_bracket(k, bits=65):
    low, high = Fraction(0), Fraction(1)
    for _ in range(bits):
        s = (low + high)/2
        for extra in (2, 8, 24, 64):
            _, floor, ceil = interval_at(s.numerator, s.denominator, extra=extra, precision=100)
            if floor >= k:
                high = s
                break
            if ceil < k:
                low = s
                break
        else:
            raise ArithmeticError("enlarge the tail in the inertia bracket")
    return low/(1+low*low), high/(1+high*high)


def enumerated_coefficients(degree):
    """Generate involutions by selecting a fixed point or a transposition."""
    def count(n):
        permutation = list(range(n))
        four = tuple(combinations(range(n), 4))

        def visit(remaining):
            if not remaining:
                for a, b, c, d in four:
                    # Both forbidden patterns have largest first and smallest last.
                    if permutation[a] > max(permutation[b], permutation[c]) and min(
                        permutation[b], permutation[c]
                    ) > permutation[d]:
                        return 0
                return 1
            a, *rest = remaining
            total = visit(rest)
            for j, b in enumerate(rest):
                permutation[a], permutation[b] = b, a
                total += visit(rest[:j] + rest[j+1:])
                permutation[a], permutation[b] = a, b
            return total

        return visit(list(range(n)))

    return [count(n) for n in range(degree+1)]


def check_formal_fraction(degree=9):
    """Compare the combinatorial germ with the Jacobi fraction modulo s^(degree+1)."""
    def polynomial(terms):
        return [sum(c for j, c in terms if i == j) for i in range(degree+1)]

    def inverse(f):
        assert f[0] == 1
        result = [1]
        for i in range(1, degree+1):
            result.append(-sum(f[j]*result[i-j] for j in range(1, i+1)))
        return result

    def subtract_shift(f, g, j):
        return [a - (g[i-j] if i >= j else 0) for i, a in enumerate(f)]

    # Numerator on edge j is s^(4j+6), so terms past this depth have no effect.
    tail = polynomial([(0, 1)])
    for j in reversed(range(degree+1)):
        if j == 0:
            diagonal = polynomial([(0, 1), (1, -1), (2, -1)])
        else:
            diagonal = polynomial([(0, 1), (2, -2), (4, 1),
                                   (2*j+1, -1), (2*j+3, -1)])
        tail = subtract_shift(diagonal, inverse(tail), 4*j+6)
    entry = inverse(tail)
    actual = subtract_shift(entry, entry, 4)
    counts = enumerated_coefficients(degree)
    expected = [counts[0]] + [0]*degree
    for n in range(1, degree+1):
        for j in range((degree-n)//2+1):
            expected[n+2*j] += counts[n] * (-1)**j * comb(n+j-1, j)
    assert actual == expected
    print(f"Direct involution counts through degree {degree}: {counts}")


if __name__ == "__main__":
    check_formal_fraction()
    for exponent in range(2, 13):
        n, lo, hi = interval_at(2**exponent-1, 2**exponent)
        if exponent <= 4:
            assert (n, lo, hi) == exact_small(exponent)
        assert lo == hi, (n, lo, hi)
        s = 1 - 2.0**(-exponent)
        h = -2*log(s)
        residual = h*lo + 2*log1p(-s*s)
        print(f"1-2^-{exponent:02}  {n:6} rows  {lo:6} poles  scaled residual {residual:+.8f}")

    for k in (1, 2, 3, 10, 100):
        lower, upper = pole_bracket(k)
        assert 0 < upper-lower < Fraction(1, 10**18)
        mid = (lower+upper)/2
        midpoint = Context(prec=27).divide(Decimal(mid.numerator), Decimal(mid.denominator))
        print(f"pole {k:3}: x ≈ {midpoint:.16f}; exact bracket [{lower}, {upper}]")
