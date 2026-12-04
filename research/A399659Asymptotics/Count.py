"""Coefficient cross-check independent of the continued fraction."""
from collections import defaultdict
from decimal import Decimal, localcontext
from itertools import combinations
from Bounds import CELLS, pole_bounds


def motzkin_counts(limit):
    # Definition 8.2. A level step at height h starts a requirement for h downs.
    states = {(0, 0): 1}
    result = []
    for length in range(limit+1):
        result.append(states.get((0,0), 0))
        nxt = defaultdict(int)
        for (height, owed), count in states.items():
            assert 0 <= owed <= height
            # Any retained state can still return to height zero by the limit.
            if height+1 <= limit-length-1:
                nxt[height+1, owed] += count
            if height:
                nxt[height-1, max(0, owed-1)] += count
            if owed == 0 and height <= limit-length-1:
                nxt[height, height] += count
        states = nxt
    return result


def direct(n):
    p = [-1]*n
    positions = list(combinations(range(n), 4))
    def walk():
        try:
            i = p.index(-1)
        except ValueError:
            return int(all(
                not (p[i] > max(p[j],p[k]) and p[l] < min(p[j],p[k]))
                for i,j,k,l in positions))
        p[i] = i
        total = walk()
        p[i] = -1
        for j in range(i+1,n):
            if p[j] == -1:
                p[i], p[j] = j, i
                total += walk()
                p[i], p[j] = -1, -1
        return total
    return walk()


def display():
    counts = motzkin_counts(400)
    assert counts[:11] == [direct(n) for n in range(11)]
    assert counts[:33] == [
        1,1,2,4,8,18,38,87,192,440,998,2290,5272,12136,28150,65062,151474,
        351442,819786,1908065,4456038,10396496,24300848,56795386,132852610,
        310877688,727668738,1704196516,3991328120,9353198388,21916754100,
        51381073707,120448701730]
    mu1, c1, _ = pole_bounds(CELLS[0])
    mu2, c2, _ = pole_bounds(CELLS[1])
    with localcontext() as ctx:
        ctx.prec = 70
        from Bounds import SCALE
        cv = lambda i: Decimal(i.lo+i.hi)/(2*SCALE)
        mu1, c1, mu2, c2 = map(cv, (mu1,c1,mu2,c2))
        print('Direct involutions through n=10 and tabulated coefficients through n=32 agree.')
        print('  n  a(n)/mu1^n        (a(n)-C1*mu1^n)/mu2^n')
        for n in (100,200,300,400):
            a = Decimal(counts[n])
            leading = a/mu1**n
            second = (a-c1*mu1**n)/mu2**n
            print(f'{n:3}  {leading:.12f}    {second:.12f}')
        assert abs(leading-c1) < Decimal('1e-14')
        assert abs(second-c2) < Decimal('0.00001')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    display()
