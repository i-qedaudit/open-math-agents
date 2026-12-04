"""Exact polynomial coefficients for the negative endpoint of OEIS A399659."""
from collections import defaultdict
from fractions import Fraction
from math import factorial
from pathlib import Path
import sys

# The preceding paper supplies independently rounded Bessel and continued-fraction enclosures.
sibling = Path(__file__).resolve().parent.parent / "InvolutionNegativeEndpoint"
if sibling.is_dir():
    sys.path.insert(0, str(sibling))
from InvolutionNegativeEndpoint import bessel_integrals, jacobi, number

Q = Fraction
U, V = 0, 1
BASE = {(0, U): Q(1)}


def combine(*weighted):
    result = defaultdict(Fraction)
    for scale, profile in weighted:
        for basis, value in profile.items():
            result[basis] += scale * value
    return {key: value for key, value in result.items() if value}


def derivative(profile):
    result = defaultdict(Fraction)
    for (power, component), value in profile.items():
        result[power, component] += power * value
        if component == U:
            result[power, V] += value
        else:
            result[power, V] += value
            result[power+1, U] += value
    return combine((1, result))


def difference_jet(profile, n):
    """The numerator (D-1/2)^n f-(-1/2)^n f of the conjugated difference."""
    result = profile
    for _ in range(n):
        result = combine((1, derivative(result)), (Q(-1, 2), result))
    return combine((1, result), (-Q(-1, 2)**n, profile))


def stencil_coefficient(profile, k):
    n = 2*k+2
    jet = difference_jet(profile, n)
    assert all(power >= 1 for power, _ in jet)
    lowered = {(power-1, component): c for (power, component), c in jet.items()}
    factor = Q(2, factorial(n))
    return combine((factor, profile), (-factor, lowered))


def particular(forcing):
    """Invert the unperturbed operator, setting the free constant U coefficient to zero."""
    result = {}
    top = max((k for k, _ in forcing), default=-1)
    for j in range(top, -1, -1):
        a = (-forcing.get((j, V), 0) - (j+1)*(j+2)*result.get((j+1, V), 0)) / Q(2*(j+1))
        b = (-forcing.get((j, U), 0) - j*(j+1)*a) / Q(1+2*j)
        result[j+1, U] = a
        result[j, V] = b
    result = combine((1, result))
    assert stencil_coefficient(result, 0) == forcing
    return result


def profiles(order):
    result = [BASE]
    assert stencil_coefficient(BASE, 0) == {}
    for n in range(1, order+1):
        forcing = combine(*[(-1, stencil_coefficient(result[j], n-j)) for j in range(n)])
        result.append(particular(forcing))
    return result


def clean(coefficients):
    values = list(map(Q, coefficients))
    while values and not values[-1]:
        values.pop()
    return tuple(values)


def add(*polynomials):
    length = max(map(len, polynomials), default=0)
    return clean(sum(p[k] for p in polynomials if len(p)>k) for k in range(length))


def scale(c, p):
    return clean(c*v for v in p)


def multiply(p, q):
    values = [Q(0)] * (len(p)+len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            values[i+j] += a*b
    return clean(values)


def scaled_trace(profile):
    """L times the trace at s=1, as a polynomial in L=2/(2+C)."""
    a = sum(c for (_, wave), c in profile.items() if wave == U)
    b = sum(c for (_, wave), c in profile.items() if wave == V)
    return clean((-2*b, a+2*b))


def coordinate_powers(N):
    # The coefficients of (1-sech(sqrt(y)/2))^j; y=h^2.
    cosh = [Q(1, 4**n*factorial(2*n)) for n in range(N+1)]
    secant = [Q(1)]
    for n in range(1, N+1):
        secant.append(-sum(cosh[k]*secant[n-k] for k in range(1, n+1)))
    chord = [Q(0)] + [-v for v in secant[1:]]
    result = [[Q(1)]+[Q(0)]*N]
    for _ in range(N):
        previous = result[-1]
        result.append([sum(chord[i]*previous[n-i] for i in range(n+1)) for n in range(N+1)])
    return result


def physical_coefficients(N):
    modes = profiles(N)
    trace = [scaled_trace(f) for f in modes]
    current = []
    for n in range(N+1):
        values = []
        for j, f in enumerate(modes[:n+1]):
            k = 2*(n-j)+1
            values.append(scale(-Q(1, factorial(k)), scaled_trace(difference_jet(f, k))))
        current.append(add(*values))
    if N >= 2:
        # Undo the scaling L(a-bC) and verify the independent capacity quotient.
        def unscaled(pair):
            offset, slope = (tuple(pair) + (0, 0))[:2]
            return clean((slope+offset, offset/2))

        capacity = []
        for n in range(3):
            previous = [multiply(capacity[k], unscaled(trace[n-k])) for k in range(n)]
            capacity.append(add(unscaled(current[n]), scale(-1, add(*previous))))
        assert capacity == [(0, 1), (Q(-3,72), Q(14,72), Q(1,72)),
                            (Q(17,43200), Q(151,25920), Q(1009,86400), Q(1,5184))]
    top, bottom = [], []
    for n in range(N+1):
        top.append(add(*[scale(Q(2, factorial(2*k+1)), trace[n-k]) for k in range(n+1)]))
        boundary = [scale((1+Q(1, 4**k))/factorial(2*k+1), trace[n-k]) for k in range(n+1)]
        bottom.append(add(current[n], *boundary))
    assert bottom[0] == (2,) and top[0] == (0, 2)
    if N:
        assert bottom[1][1] == -Q(1, 6)
    powers = coordinate_powers(N)
    answer = []
    for n in range(N+1):
        known = []
        for j, p in enumerate(answer):
            term = add(*[scale(powers[j][n-k], bottom[k]) for k in range(n+1)])
            known.append(multiply(p, term))
        residual = add(top[n], scale(-1, add(*known)))
        answer.append(scale(1/(bottom[0][0]*powers[n][n]), residual))
        assert len(answer[n]) == n+2 and answer[n][-1] == Q(2, 3)**n
    return answer


def evaluate(poly, x):
    result = number(0)
    for coefficient in reversed(poly):
        result = result*x + number(coefficient)
    return result


def main():
    polys = physical_coefficients(10)
    assert polys[0] == (0, 1)
    assert polys[1] == (Q(-2,9), Q(2,9), Q(2,3))
    assert scale(8100, polys[2]) == (-10808, 21416, -11385, 3600)
    print("Exact rational recurrence verified through degree 10; polynomial degrees and leading coefficients all agree.")
    k0, k1 = bessel_integrals(degree=28, panels_per_unit=64)
    limit = number(2)/(number(2)+k0/k1)
    values = [evaluate(p, limit) for p in polys]
    assert number('-0.005721400019081314787911').hi < values[2].lo
    assert values[2].hi < number('-0.005721400019081314787910').lo
    for n in range(2, 7):
        print(f"P_{n}(L) =", values[n].show(24))
    for exponent in (3, 4, 5, 6, 7, 8):
        r = Q(2**exponent-1, 2**exponent)
        w = number((1-r)**2/(1+r*r))
        value = jacobi(r, 16*2**exponent)
        residual = value
        for k in range(6):
            residual = (residual-values[k])/w
            if k in (1, 3, 5):
                err = residual-values[k+1]
                assert err.width() < number(Q(1,10**12)).hi
                assert max(err.lo.copy_abs(), err.hi.copy_abs()) < w.lo
                print(f"r={r} scaled remainder after degree {k} =", residual.show(14))


if __name__ == "__main__":
    main()
