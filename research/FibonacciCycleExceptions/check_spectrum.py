"""Check the small spectra by exact characteristic polynomials and the long range by integer arithmetic."""
from math import gcd, prod

def fibonacci_word(n):
    prev, word = [1], [1, 2]
    while len(word) < n:
        prev, word = word, word + prev
    return word[:n]

def continuant(weights, diagonal, start, end):
    """det(XI-L) on a path from start to end, using increasing degree order."""
    prev, current = [], [1]
    for j in range(start, end + 1):
        new = [0, *current]
        for k, c in enumerate(current):
            new[k] -= diagonal[j]*c
        if prev:
            weight_squared = weights[j-1]**2
            for k, c in enumerate(prev):
                new[k] -= weight_squared*c
        prev, current = current, new
    return current

def cycle_polynomial(weights):
    n = len(weights)
    diagonal = [w + weights[j-1] for j, w in enumerate(weights)]
    poly = continuant(weights, diagonal, 0, n-1)
    inner = continuant(weights, diagonal, 1, n-2)
    for k, coeff in enumerate(inner):
        poly[k] -= weights[-1]**2 * coeff
    poly[0] += 2*(-1)**(n-1)*prod(weights)
    assert poly[0] == 0 and poly[-1] == 1
    return poly

def primitive(poly):
    while poly and not poly[-1]:
        poly.pop()
    if not poly:
        return []
    content = gcd(*poly)
    if poly[-1] < 0:
        content = -content
    return [c//content for c in poly]

def polynomial_gcd(a, b):
    """Euclid's algorithm in Q[X], removing integer content after each subtraction."""
    a, b = primitive(a), primitive(b)
    while b:
        while len(a) >= len(b):
            offset = len(a)-len(b)
            common = gcd(a[-1], b[-1])
            left, right = b[-1]//common, a[-1]//common
            remainder = [left*c for c in a]
            for i, c in enumerate(b):
                remainder[offset+i] -= right*c
            a = primitive(remainder)
        a, b = b, a
    return a

def evaluate(poly, x):
    value = 0
    for c in reversed(poly):
        value = value*x+c
    return value

def family_sizes(limit):
    a, b = 2, 3
    family = {}
    while 4*b <= limit:
        family[4*b] = b
        a, b = b, a+b
    return family

def check_small(limit=120):
    word = fibonacci_word(limit)
    family = family_sizes(limit)
    pairs = []
    unit_deficits = []
    for n in range(3, limit+1):
        P = cycle_polynomial(word[:n])
        derivative = [k*c for k, c in enumerate(P) if k]
        common = polynomial_gcd(P, derivative)
        deficit = len(common)-1
        expected = family.get(n, int(n in (33, 53, 106)))
        assert deficit == expected, (n, deficit, expected)
        if deficit == 1:
            unit_deficits.append(n)
        pairs.extend((n,r) for r in range(9) if evaluate(common,r) == 0)
    assert pairs == [(20,1), (32,2), (33,1), (53,1), (106,1)]
    assert unit_deficits == [33,53,106]
    print(f"Exact characteristic-polynomial gcds agree at every length 3 through {limit}.")
    print("Repeated rational eigenvalues:", pairs)

def range_check(limit=8000):
    family = family_sizes(limit)
    # Use Y=769 here. The Lean certificate independently uses Y=1009.
    y = 769
    a, b, c, d, scale = 1, 0, 0, 1, 1
    worst = 0
    for n, weight in enumerate(fibonacci_word(limit), 1):
        w2 = 2*weight
        a, b, c, d, scale = ((w2+y)*a+2*c, (w2+y)*b+2*d,
                              weight*y*a+w2*c, weight*y*b+w2*d, w2*scale)
        if n <= 400 or n in family:
            continue
        g = gcd(a-scale, b, c, d-scale)
        assert 0 < g < (y-16)**2, (n,g)
        worst = max(worst,g)
    print(f"At Y={y} all {limit-400-sum(n>400 for n in family)} non-family lengths from 401 through {limit} passed the degree bound.")
    print("Largest gcd in that check:", worst)

if __name__ == "__main__":
    check_small()
    range_check()
