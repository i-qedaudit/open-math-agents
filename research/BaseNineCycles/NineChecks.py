"""Check complete integer orbits by subtracting the two sorted digit strings."""
from collections import Counter
from math import gcd


def step(word, base):
    ascending = sorted(word)
    answer = []
    borrow = 0
    for a, b in zip(ascending, reversed(ascending)):
        dig = a - b - borrow
        borrow = int(dig < 0)
        answer.append(dig + base * borrow)
    assert borrow == 0
    while answer and answer[-1] == 0:
        answer.pop()
    return answer[::-1]


def value(word, base):
    n = 0
    for d in word:
        n = base * n + d
    return n


def phases(k):
    q = 2 ** (k - 5)
    yield 2, 5, 2, 16*q - 14, 16*q - 3
    yield 4, 5, 4, 32*q - 28, 3
    for i in range(k - 4):
        p = 2 ** i
        yield 6*p, 2*p, 6*p, 4*p, 32*q + 1 - 32*p
    yield 2, 12*q - 2, 2, 4*q - 2, 4*q - 1
    yield 3, 8*q - 6, 4, 16*q - 2, 1


def counts(state, t):
    p, q, r, s, c = state
    hist = [1] + [p, q, r, s, r, q, p, c] * t
    hist[-1] += 1
    return tuple(hist)


def verify(k, t):
    base = 8*t + 1
    histograms = [counts(row, t) for row in phases(k)]
    assert len(set(histograms)) == len(histograms) == k
    final = histograms[-1]
    seed = [d for d, n in enumerate(final) for _ in range(n)]
    start = step(seed, base)
    width = t * (2**k + 1) + 2
    assert sum(d <= 5 for d in start) == start.count(base-1) == 2**(k-1)-2
    if (k, t) == (5, 1):
        assert ''.join(map(str, start)) == '87665432220888888888888876665432211'
    word = start
    for i, hist in enumerate(histograms):
        assert (word == start) == (i == 0)
        assert len(word) == width and word[0] == base - 1
        actual = Counter(word)
        assert tuple(actual[j] for j in range(base)) == hist
        assert min(hist) == 1 and hist[0] == 1 and hist[-1] > 1
        assert gcd(*hist[1:-1], hist[-1] - 1) == 1
        successor = step(word, base)
        if width <= 256:
            digits = sorted(word)
            assert value(successor, base) == value(digits[::-1], base) - value(digits, base)
        word = successor
    assert word == start


def main():
    samples = ([(k, t) for k in range(5, 10) for t in range(1, 64, 2)]
               + [(k, t) for k in range(10, 13) for t in range(1, 10, 2)]
               + [(k, t) for k in range(13, 17) for t in (1, 3)])
    for k, t in samples:
        verify(k, t)
    print(f"Verified {len(samples)} exact integer cycles in {len(set(t for _, t in samples))} bases.")
    print(f"Checked {sum(k for k, _ in samples):,} subtraction steps, all digit counts, and all prefix/suffix collisions.")


if __name__ == "__main__":
    main()
