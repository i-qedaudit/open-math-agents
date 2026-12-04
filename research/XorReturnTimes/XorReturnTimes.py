"""Reproduce the return and first-visit formulas for Hutchinson's XOR walk.

Only the Python standard library is needed. Indices of sequence terms are
one-based; the walk iterator emits zero-based times for counter comparisons.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import accumulate, islice


def steps():
    counts = Counter()
    vertex = 0
    time = 0
    while True:
        label = counts[vertex]
        yield time, vertex, label, counts
        counts[vertex] += 1
        vertex ^= label
        time += 1


def gray(x):
    return x ^ (x >> 1)


def thresholds(k):
    """Last index of each binary valuation among 1 through k-1."""
    b = k - 1
    return [b - (b - (1 << r)) % (2 << r) for r in range(b.bit_length())]


def length(k):
    if k == 0:
        return 0
    b = k - 1
    mask = 0
    upper = k
    total = 0
    events = sorted(((last, 1 << r) for r, last in enumerate(thresholds(k))), reverse=True)
    for last, bit in events:
        rank = mask.bit_count() + bool(gray(b) & ~mask)
        total += (upper - last) << rank
        mask |= bit
        upper = last
    return total + (upper << (mask.bit_count() + bool(gray(b) & ~mask)))


def capacity(k, vertex):
    if k == 0:
        return 0
    last = thresholds(k)

    def width(x):
        support = gray(x)
        if support.bit_length() > len(last):
            return 0
        return min((last[r] for r in range(len(last)) if support & (1 << r)), default=k)

    return max(width(vertex), width(vertex ^ (k - 1)))


def direct_capacities(k):
    """Independent reference obtained by forming all finite XOR spans."""
    span = {0}
    caps = Counter()
    for label in reversed(range(k)):
        span |= {x ^ label for x in span}
        caps.update(span)
    return caps


def weight(bit):
    return 2 if bit == 0 else (5 * 4**bit + 10) // 6


def first(vertex):
    return 1 + sum(weight(r) for r in range(vertex.bit_length()) if vertex & (1 << r))


def record(index):
    r = index - 1
    return 2 if r == 0 else (5 * 4**r - 15 * r + 22) // 9


def period(k):
    size = 4
    while 3 * size < 4 * k:
        size *= 2
    return size


def check_table(name, rows, expected):
    digest = sha256()
    count = 0
    for index, value in rows:
        digest.update(f"{index} {value}\n".encode("ascii"))
        count += 1
    assert digest.hexdigest() == expected, name
    print(f"{name}: {count} published index/value pairs reproduced")


def check():
    direct = {k: direct_capacities(k) for k in range(129)}
    for k, caps in direct.items():
        assert sum(caps.values()) == length(k)
        assert all(capacity(k, x) == caps[x] for x in range(257))
    print("All returns k=0..128: Gray thresholds agree with independent finite spans at 257 vertices")

    ranks = defaultdict(list)
    initial = []
    labels = []
    maximum = 0
    seen_returns = set()
    for time, x, label, counts in steps():
        maximum = max(maximum, x)
        assert maximum & x == x
        if time < 10000:
            labels.append(label)
        if time < 25000:
            initial.append(x)
        if x == 0 and label <= 128:
            assert time == length(label) and counts == direct[label]
            seen_returns.add(label)
        if x < 512 and len(ranks[x]) < 64:
            ranks[x].append(time + 1)
        assert label <= counts[0]
        if time == 512**2:
            break
    assert seen_returns == set(range(129))
    assert all(len(ranks[x]) == 64 for x in range(512))
    for x in range(512):
        assert ranks[x][0] == first(x)
        for k in range(1, 65):
            y = x % period(k)
            assert ranks[x][k-1] - ranks[x][0] == ranks[y][k-1] - ranks[y][0]
    print("Walk through time 262144: 129 complete return profiles; first 64 visits at all 512 vertices")
    assert [ranks[x][2]-ranks[x][0] for x in range(4)] == [4, 10, 4, 4]
    assert [ranks[x][3]-ranks[x][0] for x in range(8)] == [10, 32, 30, 6, 10, 14, 12, 6]
    for m in range(2, 10):
        size = 1 << m
        caps = [capacity(size, x) for x in range(size)]
        assert length(size) == (5*size**2 + 4)//6
        assert min(caps) == caps[size//4] == 3*size//4
    for n in range(1, 8192):
        assert first(n)-first(n-1) == record((n & -n).bit_length())
    check_table("A340488", enumerate(initial, 1),
                "3d03a92b350b98b47e8a5632d57b999bb406c1e85c4ed646a9cf17448cd28217")
    check_table("A340500", enumerate(islice(accumulate(initial, max), 18218), 1),
                "a90b871dda5edd93b340efc81e96b14d87d98a1686ed01949bd028a5798cdafd")
    check_table("A336033", enumerate(labels, 1),
                "39cfbc3cf701de38dc85aa755b8c0072b5471334a768596a1c9d87e5d878c7f6")
    check_table("A340494", ((n, first(n)) for n in range(8192)),
                "f585606e991652a20fdc6921f29712a6a9e436c995b6003c03dd5e323416bbca")
    check_table("A340495", ((j, record(j)) for j in range(1, 23)),
                "ad32083f08fbfa20b83cabaafc5caf0c7802c68fb184fbe153c86ca05069ad12")
    check_table("A336190", ((k, length(k)+1) for k in range(8193)),
                "86662ed3d9962d1519d5fefbf87678f79c14b32b05fce27a8cc665e61309a562")
    k = 10**12 + 37
    print(f"Zero number {k+1} has one-based position {1+length(k)}")


if __name__ == "__main__":
    check()
