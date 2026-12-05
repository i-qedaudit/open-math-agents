"""Test the finite-field congruence for tree Vandermonde coefficients over the integers."""
from functools import cache
from itertools import permutations, product
from math import comb, factorial
from random import Random


def coefficient(parent):
    """Expand the Vandermonde determinant, then extract coefficients from leaves to root."""
    order = len(parent) // 2
    size = len(parent)
    result = 0
    for labels in permutations(range(1, size)):
        powers = [0, *labels]
        factor = 1
        for v in range(size-1, 0, -1):
            if powers[v] < order:
                break
            factor *= comb(powers[v], order)
            powers[parent[v]] += powers[v] - order
        else:
            assert powers[0] == 0
            parity = sum(x > y for i, x in enumerate(labels) for y in labels[i+1:]) % 2
            result += (-1 if parity else 1) * factor
    return result


def signed_extensions(parent):
    """Append each available vertex. Its new inversions are the larger vertices already present."""
    size = len(parent)
    @cache
    def visit(mask):
        if mask == (1 << size) - 1:
            return 1
        total = 0
        for v in range(size):
            if (mask >> v) & 1 or (v and not ((mask >> parent[v]) & 1)):
                continue
            sign = -1 if (mask >> (v + 1)).bit_count() % 2 else 1
            total += sign * visit(mask | (1 << v))
        return total
    return visit(0)


def matching(parent):
    """Leaf elimination finds the unique possible perfect matching."""
    neighbors = [set() for _ in parent]
    for v, p in enumerate(parent[1:], 1):
        neighbors[v].add(p)
        neighbors[p].add(v)
    active = set(range(len(parent)))
    pairs = []
    while active:
        a = min(active, key=lambda v: (len(neighbors[v]), v))
        if not neighbors[a]:
            return []
        b, = neighbors[a]
        pairs.append(tuple(sorted((a,b))))
        active.difference_update((a,b))
        for v in neighbors[b]:
            neighbors[v].discard(b)
        neighbors[b].clear()
    return sorted(pairs)


def predicted(parent):
    pairs = matching(parent)
    if not pairs:
        return 0
    index = {v: i for i, pair in enumerate(pairs) for v in pair}
    children = [[] for _ in pairs]
    for v, p in enumerate(parent[1:], 1):
        if index[v] != index[p]:
            children[index[p]].append(index[v])
    def subtree(v):
        size = 1
        ways = 1
        for c in children[v]:
            count, extensions = subtree(c)
            ways *= comb(size-1+count, count) * extensions
            size += count
        return size, ways
    size, extensions = subtree(index[0])
    assert size == len(pairs)
    crossings = sum(a < c < b < d for a,b in pairs for c,d in pairs)
    return (-1)**crossings * extensions


def spider(lengths):
    parent = [-1]
    for length in lengths:
        last = 0
        for _ in range(length):
            parent.append(last)
            last = len(parent)-1
    return tuple(parent)


def compositions(total):
    if total == 0:
        yield ()
    for k in range(1,total+1):
        for tail in compositions(total-k):
            yield (k,*tail)


def spider_prediction(lengths):
    if sum(k%2 for k in lengths) != 1:
        return 0
    ways = factorial(sum(k//2 for k in lengths))
    for k in lengths:
        ways //= factorial(k//2)
    return ways


def main():
    small = 0
    for size in (2, 4, 6, 8):
        for tail in product(*(range(j) for j in range(1, size))):
            parent = (-1, *tail)
            assert signed_extensions(parent) == predicted(parent), parent
            small += 1
    print(f"Verified exact sign imbalance for all {small} increasing trees of even size through eight", flush=True)
    rng = Random(2718)
    for q,p in ((2,2),(3,3),(4,2),(5,5)):
        if q <= 3:
            trees = [(-1,*tail) for tail in product(*[range(j) for j in range(1,2*q)])]
        else:
            tests = 65 if q == 4 else 8
            trees = [(-1,*(rng.randrange(j) for j in range(1,2*q))) for _ in range(tests)]
            selected = list(compositions(2*q-1))
            trees += [spider(ds) for ds in rng.sample(selected, 9 if q==4 else 3)]
        for parent in trees:
            actual = coefficient(parent)
            expected = predicted(parent)
            assert signed_extensions(parent) == expected, parent
            assert (actual-expected)%p == 0, (q,parent,actual,expected)
        for lengths in compositions(2*q-1):
            assert spider_prediction(lengths) == predicted(spider(lengths))
        print(f"q={q}: checked {len(trees)} tree coefficients and every arm composition",flush=True)


if __name__=="__main__":
    main()
