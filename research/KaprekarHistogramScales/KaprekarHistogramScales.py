"""Finite checks for the distribution of class sizes after one Kaprekar subtraction."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod


def positional(base, digits):
    number = 0
    for digit in digits:
        number = number * base + digit
    return number


def histogram(base, width, padded, number):
    counts = [0] * base
    while number:
        number, digit = divmod(number, base)
        counts[digit] += 1
    if padded:
        counts[0] += width - sum(counts)
    return tuple(counts)


def gap_outputs(base, width):
    """Evaluate sorted digit gaps by positional subtraction, before identifying any histograms."""
    m = width // 2
    differences = [base ** (width - i - 1) - base ** i for i in range(m)]
    values = {}
    for row in combinations_with_replacement(range(base), m):
        result = sum(d * place for d, place in zip(reversed(row), differences))
        positive = tuple(d for d in row if d)
        if len(positive) == 0:
            code = ()
        elif len(positive) == 1:
            u = positive[0] - 1
            code = (min(u, base - 1 - u),)
        else:
            lo, hi = positive[0], positive[-1]
            inside = tuple(sorted(min(d, base - 1 - d) for d in positive[1:-1]))
            code = (min(hi, base - hi), min(lo, base - lo), inside)
        assert result not in values
        values[result] = code
    return values


def occupancies(dim, total):
    """Split an integer into a fixed number of ordered, possibly zero parts."""
    for cuts in combinations(range(total + dim - 1), dim - 1):
        bounds = (-1,) + cuts + (total + dim - 1,)
        yield tuple(b - a - 1 for a, b in zip(bounds, bounds[1:]))


def family_size(base, a, d, counts):
    active_product = prod(1 + n for n in counts[max(a - 1, d):base // 2])
    low = a < base - a and d <= a and not any(counts[:d]) and not any(counts[a + 1:])
    high = d < base - d and a <= d and not any(counts[:a - 1]) and not any(counts[d:])
    return active_product + low + high


def size_from_code(base, code):
    if not code:
        return 1
    if len(code) == 1:
        j, = code
        return len({v for v in (j + 1, base - j) if 1 <= v < base})
    a, d, labels = code
    counts = tuple(labels.count(j) for j in range((base + 1) // 2))
    return family_size(base, a, d, counts)


def verify_outputs():
    pair_count = input_count = hist_count = layer_counts = threshold_counts = 0
    for base in range(2, 13):
        s, r = base // 2, (base + 1) // 2
        for width in range(4, 23):
            m = width // 2
            if comb(m + base - 1, m) > 24_000:
                continue
            values = gap_outputs(base, width)
            ninputs = comb(width + base - 1, width)
            if ninputs <= 50_000:
                direct = {positional(base, reversed(digits)) - positional(base, digits)
                          for digits in combinations_with_replacement(range(base), width)}
                assert direct == set(values)
                input_count += ninputs
            pair_count += 1
            expected = Counter(values.values())
            for pad in (True, False):
                grouped = Counter()
                names = {}
                for number, code in values.items():
                    h = histogram(base, width, pad, number)
                    grouped[h] += 1
                    assert names.setdefault(h, code) == code
                actual = {code: grouped[h] for h, code in names.items()}
                assert len(actual) == len(grouped)
                assert actual == expected
                assert all(size_from_code(base, code) == size for code, size in actual.items())
                hist_count += len(grouped)
                by_layer = defaultdict(Counter)
                for code, size in actual.items():
                    if len(code) == 3 and code[0] == 1:
                        by_layer[code[1]][size] += 1
                all_sizes = Counter(grouped.values())
                family_card = comb(m - 2 + r, r)
                for d in range(1, s + 1):
                    assert sum(by_layer[d].values()) == family_card
                    assert max(by_layer[d]) <= m ** (s - d) + 2
                    layer_counts += 1
                missing = len(grouped) - s * family_card
                for p, q in product(range(2*s + 1), (1, 2, 3)):
                    limit = m ** p
                    total = sum(n for size, n in all_sizes.items() if size ** q <= limit)
                    inside = sum(n for sizes in by_layer.values()
                                 for size, n in sizes.items() if size ** q <= limit)
                    assert inside <= total <= inside + missing
                    threshold_counts += 1
    return pair_count, input_count, hist_count, layer_counts, threshold_counts


def difference(values, order):
    row = values
    for _ in range(order):
        row = [b - a for a, b in zip(row, row[1:])]
    return row


def verify_leading_moments():
    checks = vectors = 0
    for base in range(2, 13):
        s, r = base // 2, (base + 1) // 2
        top_power = 3
        last = r + top_power * (s - 1) + 2
        sums = {(d, k): [] for d in range(1, s + 1) for k in range(top_power + 1)}
        for n in range(last + 1):
            add = Counter()
            for counts in occupancies(r, n):
                vectors += 1
                for d in range(1, s + 1):
                    size = family_size(base, 1, d, counts)
                    for k in range(top_power + 1):
                        add[d, k] += size ** k
            for key, row in sums.items():
                row.append((row[-1] if row else 0) + add[key])
        for (d, k), row in sums.items():
            a = s - d
            degree = r + k * a
            assert all(v == factorial(k) ** a for v in difference(row, degree))
            assert not any(difference(row, degree + 1))
            checks += 1
    return checks, vectors


def verify_cutoff_bounds():
    checks = 0
    for base in range(2, 25):
        s, r = base // 2, (base + 1) // 2
        for L in (2*r, 4*r + 1, 17*r):
            for m in (L, 3*L + 1, L**(2*s) + 1):
                n, t = m - 2, m // L
                full, inner = comb(n + r, r), comb(n - r*t + r, r)
                assert (full - inner) * (n + r) <= r*r*t*full
                assert (full - inner) * L <= 2*r*r*full
                for a, q in product(range(s), (1, 2, 3)):
                    if m <= L ** (a*q):
                        continue
                    for p in {0, a*q, max(0, a*q-1), a*q+1}:
                        for f in ((t + 1)**a, m**a):
                            assert (f**q <= m**p) == (a*q <= p)
                            checks += 1
    return checks


def main():
    pairs, inputs, histograms, layers, thresholds = verify_outputs()
    moments, occupancies_checked = verify_leading_moments()
    cutoffs = verify_cutoff_bounds()
    print(f"Enumerated {histograms:,} histograms across {pairs} base-width pairs and both output conventions.")
    print(f"Direct positional subtraction checked {inputs:,} input digit multisets.")
    print(f"Checked {layers:,} finite family counts and {thresholds:,} full-population cutoff bounds.")
    print(f"Exact finite differences verified {moments} leading moment coefficients using {occupancies_checked:,} occupancy vectors.")
    print(f"Checked {cutoffs:,} power comparisons at the endpoints of the proved interior bounds.")


if __name__ == "__main__":
    main()
