"""Enclose E exp(-sqrt(2) A) using the normalized Brownian excursion moments."""
from fractions import Fraction
from math import factorial, isqrt


def atan_bounds(inv):
    # Alternating Taylor series at 1/inv. The 27th and 28th partial sums bracket arctan.
    terms = [Fraction((-1)**k, (2*k+1)*inv**(2*k+1)) for k in range(28)]
    return sum(terms), sum(terms[:-1])


def sqrt_pi_interval():
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    low, high = 16*a-4*d, 16*b-4*c
    scale = 10**24
    floor_low = isqrt(low.numerator*scale**2//low.denominator)
    floor_high = isqrt(high.numerator*scale**2//high.denominator)
    return Fraction(floor_low, scale), Fraction(floor_high+1, scale)


def enclose():
    lo_root, hi_root = sqrt_pi_interval()
    constants = [Fraction(-1, 2)]
    rational, radical = Fraction(1), Fraction(0)
    for k in range(1, 25):
        value = Fraction(3*k-4, 4)*constants[-1]
        value += sum(constants[j]*constants[k-j] for j in range(1, k))
        constants.append(value)
        if k%2:
            radical -= 4*value/factorial(3*(k//2))
            if k == 23:
                lower = rational+radical*hi_root
        else:
            j = 3*(k//2)-1
            rational += 4*value*4**j*factorial(j)/factorial(2*j)
    upper = rational+radical*lo_root
    assert 0 < lower < upper < 1
    assert upper-lower < Fraction(1, 10**17)
    return lower, upper


def main():
    lower, upper = enclose()
    places = 15
    scale = 10**places
    lo = (lower*scale).__floor__()
    hi = (upper*scale).__ceil__()
    assert hi == lo+1
    print(f'Critical avoidance at h/m^(1/4) -> 1 lies in (0.{lo:0{places}d}, 0.{hi:0{places}d}).')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    main()
