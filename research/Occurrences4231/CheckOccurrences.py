"""Independent finite checks of common arcs and 4231 occurrences."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb


def catalan(m):
    return comb(2*m, m)//(m+1)


def involutions(n):
    p = [-1]*n

    def visit():
        try:
            i = p.index(-1)
        except ValueError:
            yield tuple(p)
            return
        p[i] = i
        yield from visit()
        p[i] = -1
        for j in range(i+1, n):
            if p[j] == -1:
                p[i], p[j] = j, i
                yield from visit()
                p[i], p[j] = -1, -1
    yield from visit()


def direct(n):
    quads = list(combinations(range(n), 4))
    counts = Counter()
    pair_hist = Counter()
    occurrences = Counter()
    avoid_both = Counter()
    for p in involutions(n):
        middle_pairs = Counter()
        for i, a, b, j in quads:
            if p[i] > p[a] > p[b] > p[j]:
                break
            if p[i] > p[b] > p[a] > p[j]:
                middle_pairs[a, b] += 1
        else:
            fixed = [i for i, value in enumerate(p) if i == value]
            arcs = [(i, value) for i, value in enumerate(p) if i < value]
            h = len(fixed)
            counts[h] += 1
            occurrences[h] += middle_pairs.total()
            avoid_both[h] += not middle_pairs
            predicted = Counter()
            for a, b in combinations(fixed, 2):
                r = sum(i < a and b < j for i, j in arcs)
                if r:
                    pair_hist[h, r] += 1
                    predicted[a, b] = r*r
            assert predicted == middle_pairs, p
    for h, number in counts.items():
        m = (n-h)//2
        denominator = (2*m+1)*comb(2*m, m)
        assert number == comb(n, h)*catalan(m)
        for r in range(1, m+1):
            assert pair_hist[h, r]*denominator == number*comb(h, 2)*comb(2*m+2, m-r)
        twice_sum = (2*m+6)*4**m - (2*m+3)*comb(2*m+2, m+1)
        assert 2*denominator*occurrences[h] == number*comb(h, 2)*twice_sum
        assert finite_avoidance(m, h) == Fraction(avoid_both[h], number)
    return counts.total()


def dyck_paths(m):
    def grow(up, down, word):
        if down == m:
            yield word
        if up < m:
            yield from grow(up+1, down, word+(1,))
        if down < up:
            yield from grow(up, down+1, word+(-1,))
    yield from grow(0, 0, ())


def histogram(m):
    observed = Counter()
    for word in dyck_paths(m):
        H = [0]
        for step in word:
            H.append(H[-1]+step)
        for a, height in enumerate(H):
            u = (a+height)//2
            for b in range(a, len(H)):
                common = max(0, u-(b-H[b])//2)
                assert 2*common == max(0, height+H[b]-(b-a))
                observed[common] += 1
    assert observed.total() == (2*m+1)*comb(2*m, m)
    assert all(observed[r] == comb(2*m+2, m-r) for r in range(1, m+1))


def skeletons(h):
    # Semilength-h Dyck paths in the independently derived fixed-point fraction.
    states = {(0, 0, 0): 1}
    for length in range(2*h):
        nxt = defaultdict(int)
        for (j, returns, exponent), count in states.items():
            if j+1 <= 2*h-length-1:
                nxt[j+1, returns, exponent] += count
            if j:
                nxt[j-1, returns+(j == 1), exponent+j//2+(j%2 == 0)] += count
        states = nxt
    return {(r, a): num for (_, r, a), num in states.items()}


def finite_avoidance(m, h):
    # Lagrange substitution u=q/(1+q)^2 gives
    # [q^(m-a)] (1+q)^(2m+h) (1-q)^(-(2h-r-1)).
    targets = defaultdict(Counter)
    for (r, a), count in skeletons(h).items():
        if a <= m:
            targets[r][m-a] += count
    total = 0
    power = 2*m+h
    for r, wanted in targets.items():
        k = 2*h-r-1
        previous, current = 0, 1
        total += wanted[0]
        for j in range(max(wanted)):
            numerator = (power+k)*current + (j-1+k-power)*previous
            following, rem = divmod(numerator, j+1)
            assert rem == 0
            previous, current = current, following
            total += wanted[j+1]*current
    return Fraction(total, comb(2*m+h, h)*catalan(m))


def main():
    checked = sum(direct(n) for n in range(13))
    print(f'Checked each 4231 occurrence by its middle pair for all {checked} 4321-avoiding involutions through length 12.')
    for m in range(11):
        histogram(m)
    print('All positive common-arc counts equal the binomial formula through 10 transpositions.')
    print('The projected histograms, mean multiplicities and independent continued fraction agree with direct counting.')
    print('Exact finite avoidance probabilities at m=h^4, rounded to eight decimals:')
    for h in (2, 4, 6, 8, 10):
        value = finite_avoidance(h**4, h)
        print(f'h={h:2d}  m={h**4:5d}  {float(value):.8f}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    main()
