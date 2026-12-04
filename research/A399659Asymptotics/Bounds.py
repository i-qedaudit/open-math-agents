"""Outward-rounded dyadic interval proof of the pole and residue enclosures."""
from dataclasses import dataclass
from fractions import Fraction

SCALE = 2**224
DEPTH = 16


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def __post_init__(self):
        assert self.lo <= self.hi

    @classmethod
    def hull(cls, a, b):
        a, b = Fraction(a) * SCALE, Fraction(b) * SCALE
        return cls(a.__floor__(), b.__ceil__())

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        other = lift(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + -lift(other)

    def __rsub__(self, other):
        return lift(other) + -self

    def __mul__(self, other):
        other = lift(other)
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products)//SCALE, -((-max(products))//SCALE))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0 or self.hi < 0, 'interval division crossed zero'
        return Interval(SCALE**2//self.hi, -((-SCALE**2)//self.lo))

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        result = lift(1)
        for _ in range(n):
            result = result * self
        return result

    def in_cell(self, numerator, digits):
        den = 10**digits
        return numerator*SCALE < self.lo*den and self.hi*den < (numerator+1)*SCALE


def lift(value):
    return value if isinstance(value, Interval) else Interval.hull(value, value)


def green(s):
    """Return the outer denominator D and its derivative, enclosing all analytic tails."""
    k, dk = Interval.hull(-16, 16), Interval.hull(-600, 600)
    q = s*s
    d = (1-q)**2
    dd = -4*s*(1-q)
    for j in range(DEPTH-1, 0, -1):
        exponent = 2*j+1
        diagonal = d - s**exponent*(1+q)
        ddiagonal = dd - exponent*s**(exponent-1)*(1+q) - 2*s**(exponent+1)
        w = s**(4*j+6)
        dw = (4*j+6)*s**(4*j+5)
        next_k = (diagonal-w*k).reciprocal()
        next_dk = -(ddiagonal-dw*k-w*dk)*next_k**2
        k, dk = next_k, next_dk
    return 1-s-q-s**6*k, -1-2*s-6*s**5*k-s**6*dk


# The final entry in each row is the absolute value of the residue in x.
# Each string records the exact lower endpoint of a one-unit-last-place interval.
CELLS = [
    ('0.55885061805860623021553361615878726970173871',
     '2.348237562773644152520130878257437', '0.162428159393913312318624736481752',
     '0.069170241532998763703540123101668'),
    ('0.68215407558792298156180889047659126256687309',
     '2.148098553216584148628045466344931', '0.029910861582238064025584502269424',
     '0.013924343246472207831864148405626'),
]


def cell(text):
    digits = len(text.partition('.')[2])
    numerator = int(text.replace('.', ''))
    return numerator, digits


def pole_bounds(row):
    k, digits = cell(row[0])
    a, b = Fraction(k, 10**digits), Fraction(k+1, 10**digits)
    assert 0 < a < b < Fraction(69,100)
    left, right = green(lift(a))[0], green(lift(b))[0]
    assert left.lo > 0 and right.hi < 0
    s = Interval.hull(a, b)
    _, derivative = green(s)
    assert derivative.hi < 0
    mu = s+s.reciprocal()
    amplitude = -(1-s*s)**2 * (s*derivative).reciprocal()
    residue = amplitude*mu.reciprocal()
    for value, lower in zip((mu, amplitude, residue), row[1:]):
        assert value.in_cell(*cell(lower)), lower
    return mu, amplitude, residue


def tail_bounds():
    r = Fraction(18,25)
    gap = (1-r*r)**2 - 2*r**9*(1+r*r)
    assert gap > 0 and 1/gap < 16
    assert r**18/gap < Fraction(1,25)
    assert (1+r*r)**2 + r**3*(1+r*r) < 3
    assert 1/Fraction(69,100) - r > Fraction(7,10)
    assert 2*(33+Fraction(10,25))*3000+2*100 < 201000
    assert 16/(r-Fraction(69,100)) < 600
    assert r/(1+r*r) == Fraction(450,949)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    tail_bounds()
    for row in CELLS:
        pole_bounds(row)
        print('Certified one-unit-last-place intervals for s, mu, C, and |residue|:')
        print(' '.join(row))
