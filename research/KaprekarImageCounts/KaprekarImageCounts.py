"""Exact counts of distinct output digit histograms after one Kaprekar subtraction.

Run with Python 3. A region consists of lower coordinates, freely increasing
coordinates, and a bound on the sum of all coordinates minus the half-width.
The polynomial numerator arrays are in order of increasing exponent.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations_with_replacement
from math import comb


@dataclass(frozen=True)
class Region:
    lower: tuple
    free: frozenset
    cap: int

    def intersect(self, other):
        lower = tuple(max(x, y) for x, y in zip(self.lower, other.lower))
        for j, bound in enumerate(lower):
            if j not in self.free and self.lower[j] != bound:
                return None
            if j not in other.free and other.lower[j] != bound:
                return None
        return Region(lower, self.free & other.free, min(self.cap, other.cap))


def regions(base, padded):
    top = base - 1
    rank = top // 2 + 1
    groups = defaultdict(set)

    def insert(digits, free, pairs):
        offset = [0] * base
        for digit in digits:
            offset[digit] += 1
        offset[top] -= 2 * pairs
        lower = []
        for j in range(rank):
            coord = offset[j] // (2 if 2*j == top else 1)
            lower.append(coord)
            offset[j] -= coord
            offset[top-j] -= coord
            offset[top] += 2*coord
        groups[tuple(offset)].add(Region(tuple(lower), frozenset(free), sum(lower)-pairs))

    for a in range(1, base):
        digits = [base-a]
        if padded or a != 1:
            digits.append(a-1)
        insert(digits, (), 1)
        for d in range(1, a+1):
            free = {min(p, top-p) for p in range(d, a+1)}
            insert((base-a, top-d, d-1, a), free, 2)
    return groups


def binomial_terms(base, padded=True):
    if base < 2:
        raise ValueError("The base must be at least two")
    # Each term (h,d) contributes [m>=h] binom(m-h+d,d), with m=floor(w/2).
    terms = Counter({(0, 0): 1})
    for group in regions(base, padded).values():
        signed = Counter()
        for region in sorted(group, key=lambda x: (x.lower, sorted(x.free), x.cap)):
            changes = Counter({region: 1})
            for previous, sign in signed.items():
                overlap = previous.intersect(region)
                if overlap is not None:
                    changes[overlap] -= sign
            signed.update(changes)
            signed = Counter({key: val for key, val in signed.items() if val})
        for cell, sign in signed.items():
            terms[sum(cell.lower)-cell.cap, len(cell.free)] += sign
    return {key: val for key, val in sorted(terms.items()) if val}


def evaluate(terms, width):
    m = width // 2
    return sum(sign*comb(m-h+d, d) for (h,d), sign in terms.items() if m >= h)


def numerator(base, terms):
    # Sum I_b(2m) x^m has denominator (1-x)^(rank+1).
    rank = (base+1)//2
    coeff = Counter()
    for (h, d), sign in terms.items():
        for j in range(rank-d+1):
            coeff[h+j] += sign * (-1)**j * comb(rank-d, j)
    last = max(j for j, c in coeff.items() if c)
    return [coeff[j] for j in range(last+1)]


def literal_image(base, width, padded):
    """Every sorted input multiset, with direct integer subtraction."""
    def value(word):
        n = 0
        for d in word:
            n = base*n+d
        return n

    found = set()
    for word in combinations_with_replacement(range(base), width):
        out = value(reversed(word)) - value(word)
        counts = [0] * base
        while out:
            out, d = divmod(out, base)
            counts[d] += 1
        if padded:
            counts[0] += width-sum(counts)
        found.add(tuple(counts))
    return found


def list_image(base, width, padded):
    """Independent enumeration by literal high and low output digits."""
    top = base-1
    found = {(width if padded else 0,)+(0,)*top}
    for t in range(1, width//2+1):
        z = width-2*t
        for ascending in combinations_with_replacement(range(1,base), t):
            ds = ascending[::-1]
            result = [base-ds[0], *(top-p for p in ds[1:]), *([top]*z), ds[-1]-1, *ds[-2::-1]]
            if not padded and result[-1] == 0:
                result.pop()
            counts = [0]*base
            for d in result:
                counts[d] += 1
            found.add(tuple(counts))
    return found


def closed_terms(base):
    half, rank = base//2, (base+1)//2
    terms = {(0, 0): 1, (1, 0): rank, (2, rank): half}
    for lower in range(1, half):
        terms[2, rank-lower] = 2*(half-lower)
    return terms


def canonical_image(base, width, padded):
    """Expand each admissible code. A repeated histogram is an error."""
    top, half, rank = base-1, base//2, (base+1)//2
    m = width//2
    found = {(width if padded else 0,) + (0,)*top}

    def add(digits, free, central):
        counts = [0]*base
        counts[top] = central
        for d in digits:
            counts[d] += 1
        for j in free:
            counts[j] += 1
            counts[top-j] += 1
        key = tuple(counts)
        if key in found:
            raise AssertionError((base, width, padded, digits, free, central))
        found.add(key)

    if m >= 1:
        for j in range(rank):
            digits = (j, top-j) if padded or j else (top,)
            add(digits, (), width-2)
    for a in range(1, half+1):
        for d in range(1, half+1):
            labels = range(min(a-1, d), rank)
            for size in range(m-1):
                for free in combinations_with_replacement(labels, size):
                    add((a, base-a, d-1, top-d), free, width-4-2*size)
    return found


def main():
    for base in range(2, 45):
        terms = closed_terms(base)
        assert binomial_terms(base, True) == terms
        assert binomial_terms(base, False) == terms
        assert sum(numerator(base, terms)) == base//2
    print("Independent inclusion-exclusion gives every binomial coefficient in bases 2 through 44.")

    direct_cases = gap_cases = input_histograms = 0
    for base in range(2, 12):
        for width in range(25 if base <= 10 else 9):
            direct = width <= (12 if base <= 5 else 8)
            predicted = evaluate(closed_terms(base), width)
            for padded in (False, True):
                canonical = canonical_image(base, width, padded)
                assert len(canonical) == predicted, (base, width, padded)
                assert list_image(base, width, padded) == canonical, (base, width, padded)
                if direct:
                    assert literal_image(base, width, padded) == canonical, (base, width, padded)
            gap_cases += 1
            if direct:
                direct_cases += 1
                input_histograms += comb(width+base-1, base-1)
    print(f"Raw gap enumeration matches the complete canonical image in both conventions over {gap_cases} base-width pairs.")
    print(f"Direct integer subtraction also matches both images on {input_histograms:,} input histograms over {direct_cases} base-width pairs.")

    decimal = closed_terms(10)
    seq = [evaluate(decimal, 2*m) for m in range(10)]
    assert seq == [1, 6, 31, 116, 321, 734, 1476, 2706, 4626, 7486]
    assert numerator(10, decimal) == [1, 0, 10, 0, -15, 12, -3]
    print("Decimal counts at half-widths 0 through 9:", *seq)


if __name__ == "__main__":
    main()
