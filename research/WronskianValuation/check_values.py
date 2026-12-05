"""Independent exact checks for the Wronskian constants at prime-power indices."""
from fractions import Fraction
from itertools import permutations, product
from math import factorial, isqrt, prod


def vandermonde(points):
    return prod(b-a for j, b in enumerate(points) for a in points[:j])


def diagonal_coefficient(n):
    # Multiply the interval forms. Discard terms above the requested multidegree.
    m = 2*n-1
    end = (n,)*m
    terms = {(0,)*m: 1}
    for length in range(1, m+1):
        for start in range(m+1-length):
            result = {}
            for exponents, weight in terms.items():
                for j in range(start, start+length):
                    if exponents[j] < n:
                        e = exponents[:j]+(exponents[j]+1,)+exponents[j+1:]
                        result[e] = result.get(e,0)+weight
            terms = result
    return terms.get(end,0)


def nonadjacent_product(points):
    return prod(points[j]-points[i] for j in range(len(points)) for i in range(j-1))


def direct_grid(p):
    m = 2*p-1
    total = count = 0
    for tail in product(range(p),repeat=m):
        value = nonadjacent_product((0,)+tail) % p
        if value:
            total += value
            count += 1
    assert count == factorial(p-1)
    return (-total) % p


def paired_grid(p):
    total = 0
    for tail in permutations(range(1,p)):
        path = (0,)+tail
        gap = prod(y-x for x,y in zip(path,path[1:])) % p
        total += pow(vandermonde(path),4,p)*pow(gap,-1,p)
    return (-total) % p


def alternating_derivatives(n):
    """Build signed suffixes of the monomial differential-operator product."""
    m = 2*n-1
    last = (1 << m)-1
    weights = [0]*(last+1)
    degrees = [0]*(last+1)
    weights[0] = 1
    # A suffix with index set S has remaining degree sum(j-n for j in S).
    for mask in range(1,last+1):
        bit = mask & -mask
        degrees[mask] = degrees[mask ^ bit]+bit.bit_length()-n
    falling = [factorial(k)//factorial(k-n) for k in range(n,n+max(degrees)+1)]
    for mask in range(1,last+1):
        degree = degrees[mask]
        if degree < 0:
            continue
        total = 0
        bits = mask
        parity = 1
        while bits:
            bit = bits & -bits
            total += parity * weights[mask ^ bit]
            parity = -parity
            bits ^= bit
        weights[mask] = falling[degree]*total
    constant, remainder = divmod(weights[last],prod(factorial(j) for j in range(2*n)))
    assert remainder == 0 and constant > 0
    return constant


def extension_field_check(p, linear, constant):
    """Use F_p[u]/(u²+linear*u+constant), encoding a+b*u as a+p*b."""
    q = p*p
    def encode(a, b):
        return a % p + p*(b % p)

    add = [[encode(x % p+y % p, x//p+y//p) for y in range(q)] for x in range(q)]
    sub = [[encode(x % p-y % p, x//p-y//p) for y in range(q)] for x in range(q)]
    mul = [[encode((x % p)*(y % p)-constant*(x//p)*(y//p),
                   (x % p)*(y//p)+(x//p)*(y % p)-linear*(x//p)*(y//p))
            for y in range(q)] for x in range(q)]
    inverse = [None]+[mul[x].index(1) for x in range(1,q)]
    paired_sum = 0
    for tail in permutations(range(1,q)):
        path = (0,)+tail
        delta = gap = 1
        for j, y in enumerate(path):
            for x in path[:j]:
                delta = mul[delta][sub[y][x]]
            if j:
                gap = mul[gap][sub[y][path[j-1]]]
        square = mul[delta][delta]
        fourth = mul[square][square]
        assert fourth == 1
        paired_sum = add[paired_sum][mul[fourth][inverse[gap]]]
    assert paired_sum == sub[0][1]
    if q == 4:
        total = count = 0
        for tail in product(range(q),repeat=2*q-1):
            points = (0,)+tail
            value = 1
            for j,y in enumerate(points):
                for i in range(j-1):
                    value = mul[value][sub[y][points[i]]]
            total = add[total][value]
            count += value != 0
        assert total == paired_sum and count == factorial(q-1)


def prime_power_data(p, a):
    n = p**a
    valuation = a*n - (n-1)//(p-1)
    unit = (-1)**(a*p*(p+1)//2) % p
    return n, valuation, unit


def prime(p):
    return p > 1 and all(p%d for d in range(2,isqrt(p)+1))


def main():
    import argparse
    from pathlib import Path
    from urllib.request import Request, urlopen
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--oeis-table',type=Path)
    source.add_argument('--fetch-oeis',action='store_true')
    args = parser.parse_args()
    known = [1,2,90,586656]
    for n, expected in enumerate(known,1):
        h = diagonal_coefficient(n)
        c = Fraction(h*factorial(n)**(2*n-1),prod(factorial(j) for j in range(2*n)))
        assert c == expected, (n,c)
        print(f"Order {n}: interval coefficient {h}, Wronskian constant {c}.")
    calculated = {n: alternating_derivatives(n) for n in range(1,12)}
    assert [calculated[n] for n in range(1,5)] == known
    for p,a in [(2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(7,1),(11,1)]:
        n,valuation,unit = prime_power_data(p,a)
        quotient,remainder = divmod(calculated[n],p**valuation)
        assert remainder == 0 and quotient % p == unit
    print("Evaluated the original alternating derivatives exactly through order 11.")
    for p in (2,3):
        assert direct_grid(p) == 1
    for p in (2,3,5,7):
        assert paired_grid(p) == 1
    extension_field_check(2,1,1)
    extension_field_check(3,0,1)
    print("Exhausted the path grids for q = 2, 3, 4 and the paired orderings for q = 2, 3, 4, 5, 7, 9.")
    if args.oeis_table or args.fetch_oeis:
        if args.oeis_table:
            data = args.oeis_table.read_text()
        else:
            url = "https://oeis.org/A392714/b392714.txt"
            with urlopen(Request(url,headers={"User-Agent":"WronskianValuation/1.0"}),timeout=25) as f:
                data = f.read().decode()
        rows = dict(tuple(map(int,ln.split())) for ln in data.splitlines()
                    if ln.strip() and not ln.lstrip().startswith("#"))
        checked = []
        assert all(rows[n] == c for n,c in calculated.items())
        for p in range(2,max(rows)+1):
            if not prime(p):
                continue
            a = 1
            while p**a <= max(rows):
                n, valuation, unit = prime_power_data(p,a)
                if n in rows:
                    quotient, remainder = divmod(rows[n],p**valuation)
                    assert remainder == 0 and quotient % p == unit, (n,p,valuation,unit)
                    checked.append(n)
                a += 1
        assert {2,3,4,5,7,8,9,11,13,16,17,19} <= set(checked)
        print("Matched valuations and units at all published prime-power indices:",sorted(checked))


if __name__ == "__main__":
    main()
