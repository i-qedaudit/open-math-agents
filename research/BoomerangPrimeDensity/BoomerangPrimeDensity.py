"""Reproduce the elementary computations in the boomerang prime-density paper (Python 3)."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd, isqrt


def fibonacci_table(last):
    values = [0, 1]
    for _ in range(2, last + 1):
        values.append(values[-1] + values[-2])
    return values


def continued_fraction(digits):
    fraction = Fraction()
    for digit in reversed(digits):
        fraction = 1 / (digit + fraction)
    return fraction


def endpoint(digits):
    x, y = 1, 1
    for u in reversed(digits):
        x, y = u*x + y, x
    return x, y


def check_digits():
    words = 0
    for length in range(1, 8):
        for digits in product(range(1, 6), repeat=length):
            words += 1
            frac = continued_fraction(digits)
            last = digits[-1] - 1
            runs = digits[:-1] + ((last,) if last else ())
            p, q = endpoint(runs)
            assert (p, q) == (frac.denominator, frac.numerator)
            s = sum(runs)
            assert gcd(p, q) == 1 and len(runs) <= q
            assert 7 * 27**s <= (5*p + 2*q) * 20**s
            if p >= 100:
                assert 7**(s+1) <= p*p*4**(s+1)
    assert words == 97655
    print(f"All {words} continued fractions of lengths 1 through 7 over digits 1 through 5 checked.")


def check_extrema(fib):
    # The first unit starts a run. Further units either start a run or prolong the last one.
    current = [(2, 1, 1)]
    states = 0
    for s in range(1, 19):
        for x, y, d in current:
            assert x <= fib[s+2] and y <= fib[s+1]
            assert x + y + s <= fib[s+3] + d
            if x == fib[s+2]:
                assert fib[s+1] - y >= s - d
        states += len(current)
        if s < 18:
            current = [child for x, y, d in current
                       for child in ((x+y, x, d+1), (x+y, y, d))]
    assert states == (1 << 18) - 1
    print(f"The three Fibonacci inequalities hold in all {states} addition-run patterns of costs 1 through 18.")


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit+1)
    sieve[:2] = bytes(2)
    for i in range(2, isqrt(limit)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((limit-i*i)//i + 1)
    return [n for n in range(2, limit+1) if sieve[n]]


def euclidean(x, y):
    depth = weight = 0
    while y:
        digit, remainder = divmod(x, y)
        x, y = y, remainder
        depth += 1
        weight += digit
    assert x == 1
    return weight - 1, depth


def check_prices(fib):
    primes = primes_through(10000)
    fib_index = {p: s for s, p in enumerate(fib[2:])}
    digest = sha256()
    for p in primes:
        lines = []
        for q in range(1, p):
            weight, depth = euclidean(p, q)
            lines.append((p*weight + p-q, depth, q))
        slope, turns, winner = min(lines)
        assert all(slope < a for a, _, j in lines if j != winner)
        assert min(a*p+d for a, d, _ in lines) == slope*p + turns
        assert min(a+d for a, d, _ in lines) == slope+turns
        if p in fib_index:
            s = fib_index[p]
            assert (slope, turns, winner) == (s*p+fib[s], s, fib[s+1])
        digest.update(f"{p} {winner} {slope} {turns} {slope+turns} {slope*p+turns}\n".encode("ascii"))
    assert len(primes) == 1229
    print(f"All {len(primes)} primes through 10000: the least slope wins at exponent one and at the square.")
    assert digest.hexdigest() == "1840d78d606b0d3d7e8ce138d777ed95b0756f7b6d6f3e885f304822537ebb13"
    print("Sorted prime-price rows, SHA-256", digest.hexdigest())


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def lucas(p, base, factors, certified):
    total = 1
    for q in factors:
        assert q in certified or (q < 1000 and trial_prime(q))
        total *= q
    assert total == p-1 and pow(base, p-1, p) == 1
    assert all(pow(base, (p-1)//q, p) != 1 for q in set(factors))
    certified.add(p)


def check_example(fib):
    certified = set()
    lucas(370248451, 3, [2, 3, 5, 5, 11, 13, 41, 421], certified)
    p = fib[83]
    lucas(p, 3, [2, 2, 2, 13, 29, 211, 421, 370248451], certified)
    slope, turns = 81*p + fib[81], 81
    assert p == 99194853094755497 and slope == 8072672163048339163
    assert endpoint((1,) * turns) == (p, fib[82])
    rows = [
        (11, 89, 835), (13, 233, 2652), (17, 1597, 24565),
        (23, 28657, 612743), (29, 514229, 14080601),
        (43, 433494437, 17938852058), (47, 2971215073, 134839581455),
        (83, 99194853094755497, 8072672163048339163),
    ]
    for index, prime, expected_slope in rows:
        s = index - 2
        assert fib[index] == prime and (prime in certified or trial_prime(prime))
        assert s*prime + fib[s] == expected_slope
        assert endpoint((1,) * s) == (prime, fib[s+1])
    assert slope*p + turns == 800767529295702098095638451414629092
    print(f"All {len(rows)} Fibonacci examples in the table verified.")
    print(f"F_83 = {p} prime by Lucas certificates; slope {slope}, reciprocals {turns}.")
    print(f"Exact minimum at F_83 squared: {slope*p + turns}.")


if __name__ == "__main__":
    fib = fibonacci_table(84)
    check_digits()
    check_extrema(fib)
    check_prices(fib)
    check_example(fib)
