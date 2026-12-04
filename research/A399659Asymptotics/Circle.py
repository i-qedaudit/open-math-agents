"""Exact complex disk certificate for the Jacobi continued fraction of A399659."""
from functools import reduce
from math import comb, gcd

R_NUM, R_DEN = 18, 25


def add(p, q):
    out = [0] * max(len(p), len(q))
    for i, c in enumerate(p):
        out[i] += c
    for i, c in enumerate(q):
        out[i] += c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def monomial(n, c):
    return [0] * n + [c]


def determinants():
    prev, cur = [1], [1, -1, -1]
    for j in range(1, 4):
        d = add([1, 0, -2, 0, 1], add(monomial(2*j + 1, -1), monomial(2*j + 3, -1)))
        prev, cur = cur, add(mul(d, cur), mul(monomial(4*j + 2, -1), prev))
    return prev, cur


def unit_circle_coefficients(p, degree):
    """25^degree P(18z/25), including the zero-padding for a smaller degree."""
    return [c * R_NUM**j * R_DEN**(degree-j) for j, c in enumerate(p)]


def cosine_norm(p):
    """Squared modulus on the unit circle as a power polynomial in real part t."""
    size = len(p)
    polynomial = [sum(c*c for c in p)]
    previous, current = [1], [0, 1]
    for k in range(1, size):
        weight = 2 * sum(p[i+k] * p[i] for i in range(size-k))
        polynomial = add(polynomial, [weight*c for c in current])
        previous, current = current, add([0] + [2*c for c in current], [-c for c in previous])
    return polynomial


def bernstein(p, left, right, denominator):
    """Coefficients after t=(left+right*u)/(denominator*(1+u)); clear denominator."""
    degree = len(p)-1
    h = [0] * (degree+1)
    for k,c in enumerate(p):
        for i in range(k+1):
            value = c*denominator**(degree-k)*comb(k,i)*left**(k-i)*right**i
            for j in range(degree-k+1):
                h[i+j] += value*comb(degree-k,j)
    return h


def certify_circle():
    prev, cur = determinants()
    degree = len(cur)-1
    q = unit_circle_coefficients(cur, degree)
    small = unit_circle_coefficients(prev, degree)
    p = add([256*c for c in cosine_norm(q)], [-c for c in cosine_norm(small)])
    # Prove the uniform lower bound 1/2100 after undoing the factor 25^(2*degree).
    p = add([2100*c for c in p], [-R_DEN**(2*degree)])
    common = reduce(gcd, p)
    p = [c//common for c in p]
    leaves = []
    def cover(a, b, h):
        coeff = bernstein(p, a, b, h)
        if min(coeff) > 0:
            leaves.append((a, b, h))
            return
        assert h < 4096
        cover(2*a, a+b, 2*h)
        cover(a+b, 2*b, 2*h)
    cover(-1, 1, 1)
    return q, p, leaves


def disk_count(p):
    """Schur recursion. Each split either reverses the polynomial or removes a zero."""
    if len(p) == 1:
        assert p[0] != 0
        return 0, ''
    a, b = p[0], p[-1]
    assert a != 0 and b != 0 and abs(a) != abs(b)
    if abs(a) > abs(b):
        count, steps = disk_count(p[::-1])
        return len(p)-1-count, 'R'+steps
    q = [b*u-a*v for u, v in zip(p, reversed(p))]
    assert q[0] == 0 and q[-1] != 0
    common = reduce(gcd, q[1:])
    count, steps = disk_count([c//common for c in q[1:]])
    return count+1, 'D'+steps


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    q, _, leaves = certify_circle()
    count, steps = disk_count(q)
    assert count == 2
    print('Positive Bernstein intervals (left, right, denominator):', leaves)
    print('Schur degrees:', len(q)-1, 'to 0. Steps:', steps, 'Interior zeros:', count)
