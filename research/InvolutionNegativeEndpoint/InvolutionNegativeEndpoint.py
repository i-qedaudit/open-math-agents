"""Certify the Bessel constants and evaluate the negative Jacobi fraction using Python's standard library."""
from dataclasses import dataclass
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from functools import lru_cache

DOWN = Context(prec=72, rounding=ROUND_FLOOR)
UP = Context(prec=72, rounding=ROUND_CEILING)
ONE = Decimal(1)


@dataclass(frozen=True)
class Interval:
    lo: Decimal
    hi: Decimal

    def __add__(self, other):
        return Interval(DOWN.add(self.lo, other.lo), UP.add(self.hi, other.hi))

    def __neg__(self):
        return Interval(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if self.lo >= 0 and other.lo >= 0:
            return Interval(DOWN.multiply(self.lo, other.lo), UP.multiply(self.hi, other.hi))
        pairs = [(a, b) for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(DOWN.multiply(a, b) for a, b in pairs),
                        max(UP.multiply(a, b) for a, b in pairs))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ArithmeticError("division interval contains zero")
        return self * Interval(DOWN.divide(ONE, other.hi), UP.divide(ONE, other.lo))

    def exp(self):
        # Decimal.exp is correctly rounded to nearest. Expand by one representable
        # value in both directions, including for negative arguments.
        return Interval(DOWN.next_minus(DOWN.exp(self.lo)), UP.next_plus(UP.exp(self.hi)))

    def width(self):
        return UP.subtract(self.hi, self.lo)

    def show(self, places):
        quantum = Decimal((0, (1,), -places))
        return f"[{DOWN.quantize(self.lo, quantum)}, {UP.quantize(self.hi, quantum)}]"


def number(value):
    q = Fraction(value)
    a, b = Decimal(q.numerator), Decimal(q.denominator)
    return Interval(DOWN.divide(a, b), UP.divide(a, b))


def lagrange_weights(degree):
    """Integrals of the Lagrange polynomials at 0,1/m,...,1, as exact fractions."""
    nodes = [Fraction(i, degree) for i in range(degree+1)]
    weights = []
    for j, x in enumerate(nodes):
        coefficients = [Fraction(1)]
        for k, y in enumerate(nodes):
            if k != j:
                new = [Fraction(0)] * (len(coefficients)+1)
                for power, c in enumerate(coefficients):
                    new[power] -= y*c
                    new[power+1] += c
                coefficients = [c/(x-y) for c in new]
        weights.append(sum(c/(i+1) for i, c in enumerate(coefficients)))
    for k in range(degree+1):
        assert sum(w*x**k for w, x in zip(weights, nodes)) == Fraction(1, k+1)
    return weights


def bessel_integrals(degree=18, panels_per_unit=32):
    """Enclose K_0(2) and K_1(2) by interpolatory quadrature on [0,6]."""
    end = 6
    one, two = number(1), number(2)
    weights = [number(q/panels_per_unit) for q in lagrange_weights(degree)]

    @lru_cache(maxsize=2*degree+1)
    def point(index):
        t = number(Fraction(index, panels_per_unit*degree))
        et = t.exp()
        ch = (et + one/et) / two
        value = (-two*ch).exp()
        return value, ch*value

    integrals = [number(0), number(0)]
    for panel in range(end*panels_per_unit):
        for j, w in enumerate(weights):
            values = point(panel*degree+j)
            for nu, value in enumerate(values):
                integrals[nu] = integrals[nu] + w*value
    # Cauchy's estimate in |Im z|<=1 gives |f^(m+1)| <= (m+1)! for both
    # integrands. Their positive tails on [6,infinity) are <= exp(-exp(6)).
    quadrature = Fraction(end, panels_per_unit**(degree+1))
    uncertainty = Interval(number(-quadrature).lo, number(quadrature + Fraction(1, 10**100)).hi)
    return tuple(x + uncertainty for x in integrals)


def series(b, y):
    """Use monotonicity of by/(b+y) in both positive operands."""
    assert b.lo > 0 and y.lo > 0
    low = DOWN.divide(DOWN.multiply(b.lo, y.lo), UP.add(b.lo, y.lo))
    high = UP.divide(UP.multiply(b.hi, y.hi), DOWN.add(b.hi, y.hi))
    return Interval(low, high)


def jacobi(rational_r, rows):
    """Enclose the infinite fraction from terminal loads d and d+b_J at site J."""
    if not 0 < rational_r < 1 or rows < 1:
        raise ValueError("expected 0 < r < 1 and a positive tail index")
    r, one = number(rational_r), number(1)
    q = r*r
    d = (one-q)*(one-q)
    alpha = (one-q)*(one+r)
    edges = [r*q]
    for _ in range(rows):
        edges.append(edges[-1]*q)
    y = Interval(d.lo, (d+edges[-1]).hi)
    for b in reversed(edges[1:-1]):
        y = d + series(b, y)
    return (one-q*q)/(alpha+series(edges[0], y))


def exact_controls(r, rows):
    """Compare Schur elimination with ratios of exact trailing determinants."""
    q = r*r
    d, alpha = (1-q)**2, (1-q)*(1+r)
    b = [r*q**(j+1) for j in range(rows+1)]
    results = []
    for load in (d, d+b[rows]):
        y = load
        for j in range(rows-1, 0, -1):
            y = d+b[j]*y/(b[j]+y)
        eliminated = (1-q*q)/(alpha+b[0]*y/(b[0]+y))
        next_minor, current = Fraction(1), b[rows-1]+load
        for j in range(rows-1, 0, -1):
            diagonal = d + r*(1+q)*q**j
            next_minor, current = current, diagonal*current-b[j]**2*next_minor
        root = (1-q+r)*current-b[0]**2*next_minor
        assert eliminated == (1-q*q)*current/root
        results.append(eliminated)
    lo, hi = reversed(results)
    box = jacobi(r, rows)
    assert Fraction(box.lo) <= lo <= hi <= Fraction(box.hi)


def germ_coefficients(degree):
    """Recover coefficients in x from exact Jacobi series in the auxiliary variable r."""
    def monomial(exponent, coefficient=1):
        return [coefficient if j == exponent else 0 for j in range(degree+1)]

    def plus(a, b):
        return [x+y for x, y in zip(a, b)]

    def minus(a, b):
        return [x-y for x, y in zip(a, b)]

    def product(a, b):
        return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(degree+1)]

    def inverse_unit(a):
        assert a[0] == 1
        result = [1]
        for k in range(1, degree+1):
            result.append(-sum(a[j]*result[k-j] for j in range(1, k+1)))
        return result

    one = monomial(0)
    base = minus(one, monomial(2))
    mass = product(base, base)
    tail = mass
    for j in range(degree, 0, -1):
        diagonal = plus(mass, plus(monomial(2*j+1), monomial(2*j+3)))
        tail = minus(diagonal, product(monomial(4*j+6), inverse_unit(tail)))
    root = minus(plus(base, monomial(1)), product(monomial(6), inverse_unit(tail)))
    residual = product(minus(one, monomial(4)), inverse_unit(root))
    x = product(monomial(1, -1), inverse_unit(plus(one, monomial(2))))
    power = one
    coefficients = []
    for k in range(degree+1):
        coefficient = (-1)**k * residual[k]
        coefficients.append(coefficient)
        residual = minus(residual, [coefficient*v for v in power])
        power = product(power, x)
    assert all(v == 0 for v in residual)
    return coefficients


def count_involutions(size):
    """Both forbidden patterns have two interior entries between their extreme endpoints."""
    p = [-1] * size

    def visit():
        try:
            i = p.index(-1)
        except ValueError:
            for a in range(size):
                for b in range(a+3, size):
                    if sum(p[b] < v < p[a] for v in p[a+1:b]) >= 2:
                        return 0
            return 1
        p[i] = i
        total = visit()
        for j in range(i+1, size):
            if p[j] == -1:
                p[i], p[j] = j, i
                total += visit()
                p[j] = -1
        p[i] = -1
        return total

    return visit()


def main():
    k0, k1 = bessel_integrals()
    c = k0/k1
    limit = number(2)/(number(2)+c)
    slope = number(Fraction(2, 9))*(number(3)*limit*limit+limit-number(1))
    assert limit.width() < Decimal("1e-25") and slope.width() < Decimal("1e-25")
    print("K0(2) =", k0.show(25))
    print("K1(2) =", k1.show(25))
    print("F(-1/2+) =", limit.show(24))
    print("coefficient of (1+2x) =", slope.show(24))
    print("right derivative =", (number(2)*slope).show(24))
    counts = [count_involutions(n) for n in range(11)]
    assert germ_coefficients(10) == counts
    print("Jacobi series and direct involution counts agree:", counts)
    for r in (Fraction(1, 2), Fraction(2, 3), Fraction(3, 4)):
        for rows in range(1, 9):
            exact_controls(r, rows)
    print("48 finite Schur values agree with exact determinant ratios.")
    for exponent in range(2, 13):
        r = Fraction(2**exponent-1, 2**exponent)
        w = number((1-r)**2/(1+r*r))
        value = jacobi(r, 8*2**exponent)
        quotient = (value-limit)/w
        remainder = (quotient-slope)/w
        assert value.width() < Decimal("1e-58")
        assert quotient.width() < Decimal("1e-16")
        assert Decimal("-0.06") < remainder.lo <= remainder.hi < Decimal("0.2")
        print(f"r={r} F={value.show(15)}  (F-L)/w={quotient.show(12)}"
              f"  (F-L-Dw)/w^2={remainder.show(7)}")


if __name__ == "__main__":
    main()
