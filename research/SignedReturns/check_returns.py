"""Independently check signed return formulas using subsets and literal permutations."""
from collections import defaultdict
from itertools import accumulate, permutations
from math import factorial, prod


def stirling(n, k):
    row = [1] + [0] * k
    for _ in range(n):
        row = [0] + [row[j-1] + j*row[j] for j in range(1, k+1)]
    return row[k]


def total_law(values, r):
    if not values:
        return int(r == 0)
    if not r or set(values) != {-x for x in values}:
        return 0
    q, single = divmod(len(values), 2)
    h = q + single
    if r > h:
        return 0
    return (-1)**(q*single+h-r) * factorial(r)*stirling(h, r)


def pinned_law(values, cut_mask):
    if set(values) != {-x for x in values}:
        return 0
    n = len(values)
    cuts = [0] + [i for i in range(1, n) if cut_mask & 1 << (i-1)] + [n]
    sizes = [b-a for a, b in zip(cuts, cuts[1:])]
    q, single = divmod(n, 2)
    if sum(size % 2 for size in sizes) != single:
        return 0
    return (-1)**(q*single) * factorial(q) // prod(factorial(size//2) for size in sizes)


def all_subalphabets(radius):
    alphabet = tuple(range(-radius, radius+1))
    size = 1 << len(alphabet)
    partial = [0]*size
    signed = [None]*size
    signed[0] = {0: 1}
    count = 0
    for mask in range(1, size):
        bit = mask & -mask
        partial[mask] = partial[mask ^ bit] + alphabet[bit.bit_length()-1]
        row = defaultdict(int)
        if partial[mask] <= 0:
            remaining = mask
            while remaining:
                last = remaining & -remaining
                remaining ^= last
                sign = (-1)**(remaining.bit_count() % 2)
                for j, v in signed[mask ^ last].items():
                    row[j + (partial[mask] == 0)] += v*sign
        signed[mask] = row
        if partial[mask] == 0:
            values = [x for i, x in enumerate(alphabet) if mask & 1 << i]
            for j in range(len(values)+1):
                assert row[j] == total_law(values, j), (values, j)
            count += 1
    assert total_law([], 0) == 1
    print(f"Exact return counts verified on all {count+1} zero-total subsets of [{-radius},{radius}].")


def direct(values):
    n = len(values)
    empirical = [0]*(1 << max(0, n-1))
    per_r = [0]*(n+1)
    for order in permutations(range(n)):
        prefix = tuple(accumulate(values[i] for i in order))
        if any(s > 0 for s in prefix):
            continue
        inv = sum(j > k for i, j in enumerate(order) for k in order[i+1:])
        sign = (-1)**inv
        cut_mask = sum(1 << i for i, x in enumerate(prefix[:-1]) if x == 0)
        per_r[sum(x == 0 for x in prefix)] += sign
        empirical[cut_mask] += sign
    units = (n+1)//2
    for mask, value in enumerate(empirical):
        blocks = mask.bit_count() + int(n > 0)
        expected = pinned_law(values, mask) * (-1)**((units-blocks) % 2)
        assert value == expected, (values, mask, value)
    for i in range(max(0,n-1)):
        for mask in range(len(empirical)):
            if not mask & 1 << i:
                empirical[mask] += empirical[mask | 1 << i]
    for mask, value in enumerate(empirical):
        assert value == pinned_law(values, mask), (values,mask,value)
    assert per_r == [total_law(values,r) for r in range(n+1)]
    return len(empirical)


def positive_labels(n):
    counts = [0] * (n+1)
    for order in permutations(range(1, n+1)):
        gaps = [k*(n+1)-2*prefix for k, prefix in enumerate(accumulate(order), 1)]
        if any(gap < 0 for gap in gaps):
            continue
        inversions = sum(a > b for i, a in enumerate(order) for b in order[i+1:])
        counts[gaps.count(0)] += (-1)**inversions
    centered = [2*j-(n+1) for j in range(1, n+1)]
    assert counts == [total_law(centered, r) for r in range(n+1)], (n, counts)
    return counts


if __name__ == "__main__":
    all_subalphabets(8)
    alphabets = [[], [0], [-4,4], [-3,0,3], [-3,-1,1,3], [-4,-1,0,1,4],
                 [-5,-2,-1,1,2,5], [-6,-5,-1,0,1,5,6], [-7,-4,-2,-1,1,2,4,7],
                 list(range(-4,5)), [-7,1,2,4], [-5,-3,-1,0,2,7], [-9,-4,-1,0,1,3,4,6]]
    assert all(sum(v) == 0 and sorted(set(v)) == v for v in alphabets)
    cases = sum(direct(v) for v in alphabets)
    print(f"All {cases} cut sets checked both as required returns and as exact returns on {len(alphabets)} alphabets.")
    rows = [positive_labels(n) for n in range(10)]
    print("Checked every positive-label permutation through size 9. Size 6 signed counts:", rows[6][1:4])
