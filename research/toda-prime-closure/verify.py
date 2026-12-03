"""Check certificate entries by trial division and compare them to the independent sieve."""
import argparse
import math
from pathlib import Path
import re

def prime_by_trial(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % d for d in range(3, math.isqrt(n) + 1, 2)))

def entries(source, side):
    pattern = rf"private def block{side}(\d+) : List \(ℕ × ℕ\) := \[(.*?)\]"
    rows = []
    for step, text in re.findall(pattern, source, re.S):
        if int(step) != len(rows):
            raise ValueError(f"nonconsecutive blocks for {side}")
        rows.append([(int(p), int(w)) for p, w in re.findall(r"\((\d+),(\d+)\)", text)])
    return [entry for block in rows for entry in block]

def verify(source, side, excluded, filename, expected_size, log2):
    primes = [int(line) for line in filename.read_text().splitlines()]
    pairs = entries(source, side)
    if len(primes) != expected_size or primes != [p for p, _ in pairs]:
        raise ValueError(f"sieve and certificate differ for {side}")
    if primes != sorted(set(primes)):
        raise ValueError("the primes must be strictly increasing")
    product = 1
    small, large = math.factorial(56), math.factorial(3163)
    for p, w in pairs:
        if p in (2, excluded) or not prime_by_trial(p) or p > 10_000_000:
            raise ValueError(f"invalid prime {p}")
        if (4 * product) % (p - 1) or product % p == 0:
            raise ValueError(f"predecessor rule failed at {p}")
        if p > 56 and ((small if p <= 3163 else large) * w) % p != 1:
            raise ValueError(f"bad modular inverse at {p}")
        product *= p
    recorded = re.search(rf"^def {side} : ℕ := (0x[0-9a-f]+)$", source, re.M)
    if not recorded or product != int(recorded[1], 16) or product.bit_length()-1 != log2:
        raise ValueError(f"product mismatch for {side}")
    print(f"{side}: {len(primes)} primes, largest {primes[-1]}, floor(log2(product)) = {log2}")
    return product

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("avoiding_five", type=Path)
    parser.add_argument("avoiding_three", type=Path)
    args = parser.parse_args()
    source = args.lean.read_text()
    a = verify(source, "A", 5, args.avoiding_five, 1293, 26254)
    b = verify(source, "B", 3, args.avoiding_three, 84, 1534)
    if math.gcd(a, b) != 1:
        raise ValueError("the two products have a common prime")
    print("The products are coprime.")
