"""Count distinct output numerals sharing a digit histogram after Kaprekar subtraction."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb, prod


def balanced(h, n):
    if h == 0:
        return 1
    q, r = divmod(n, h)
    return (q+1)**(h-r) * (q+2)**r


def maximum(base, width):
    m = width//2
    h = base//2-1
    if m == 0 or base == 2:
        return 1
    if m == 1:
        return 1 if base == 3 else 2
    if h == 0:
        return 3
    n = m-2
    return max(3, balanced(h, n), balanced(min(2, h), n)+1)


def polynomial_fiber(base, a, d, p):
    top = base-1
    counts = Counter(p)
    broad = prod(counts[j]+1 for j in range(max(a-1, d), base//2))
    low = a < base-a and d <= a and all(d <= j <= a for j in p)
    high = d < base-d and a <= d and all(a-1 <= j <= d-1 for j in p)
    return broad + low + high


def interval_fiber(base, a, d, p):
    counts = Counter(p)
    total = 0
    for u in {a, base-a}:
        for v in {d, base-d}:
            if v > u:
                continue
            ways = 1
            for j, n in counts.items():
                k = sum(v <= x <= u for x in {j, base-1-j})
                ways *= 0 if k == 0 else 1 if k == 1 else n+1
            total += ways
    return total


def all_weights(base, width, padded):
    m, half, rank, top = width//2, base//2, (base+1)//2, base-1
    weight = {(width if padded else 0,) + (0,)*top: 1}

    def add(marks, p, z, size):
        counts = [0]*base
        counts[top] = z
        for v in marks:
            counts[v] += 1
        for j in p:
            counts[j] += 1
            counts[top-j] += 1
        h = tuple(counts)
        assert h not in weight, (base, width, padded, h)
        weight[h] = size

    if m >= 1:
        for j in range(rank):
            size = len({u for u in (j+1, base-j) if 1 <= u < base})
            add((j, top-j) if padded or j else (top,), (), width-2, size)
    for a in range(1,half+1):
        for d in range(1,half+1):
            for k in range(m-1):
                for p in combinations_with_replacement(range(min(a-1,d),rank), k):
                    size = polynomial_fiber(base, a, d, p)
                    assert size == interval_fiber(base, a, d, p)
                    add((a, base-a, d-1, top-d), p, width-4-2*k, size)
    return weight


def digits_histogram(base, width, padded, number):
    counts = [0]*base
    while number:
        number, d = divmod(number, base)
        counts[d] += 1
    if padded:
        counts[0] += width-sum(counts)
    return tuple(counts)


def positional(base, word):
    n = 0
    for d in word:
        n = n*base+d
    return n


def subtraction_values(base, width):
    return {positional(base, reversed(word)) - positional(base, word)
            for word in combinations_with_replacement(range(base), width)}


def gap_values(base, width):
    """Arithmetic differences evaluated by positional weights, including the flat input."""
    m = width//2
    weights = [base**(width-i-1) - base**i for i in range(m)]
    return {sum(v*d for v,d in zip(weights, reversed(row)))
            for row in combinations_with_replacement(range(base), m)}


def main():
    input_count = direct_pairs = wide_pairs = class_count = 0
    for base in range(2, 13):
        for width in range(21 if base <= 8 else 15):
            values = gap_values(base, width)
            assert len(values) == comb(width//2+base-1, base-1)
            if width <= (12 if base <= 5 else 8):
                direct = subtraction_values(base, width)
                assert direct == values, (base, width)
                input_count += comb(width+base-1, base-1)
                direct_pairs += 1
            spectrum = None
            for pad in (True, False):
                measured = Counter(digits_histogram(base, width, pad, n) for n in values)
                theory = all_weights(base, width, pad)
                assert measured == theory, (base, width, pad)
                assert max(measured.values()) == maximum(base, width), (base, width, pad)
                if spectrum is None:
                    spectrum = Counter(measured.values())
                else:
                    assert Counter(measured.values()) == spectrum
                class_count += len(theory)
            wide_pairs += 1
    print(f"Direct subtraction checked {input_count:,} input histograms over {direct_pairs} base-width pairs.")
    print(f"Compared {class_count:,} fiber sizes, all maxima, and both multiplicity distributions over {wide_pairs} base-width pairs.")
    outputs = defaultdict(set)
    for n in gap_values(10, 8):
        outputs[digits_histogram(10, 8, True, n)].add(n)
    example = {22108878, 82108872, 87108822, 88208712, 88708212}
    assert outputs[digits_histogram(10, 8, True, min(example))] == example
    assert len(example) == maximum(10, 8)
    print("A maximum decimal width-eight fiber contains", *sorted(example))
    print("Decimal maxima at half-widths 0 through 12:", *(maximum(10, 2*m) for m in range(13)))


if __name__ == "__main__":
    main()
