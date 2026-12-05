"""Exact checks of the fixed-point and descent refinement, using only Python's standard library."""
from collections import defaultdict
from itertools import combinations
from math import comb

N = 24
PREC = N + 1  # The return series Q is 1 + z*x*F.
ZERO = (0,)*(PREC+1)
ONE = (1,) + ZERO[1:]


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def scale(k, a):
    return tuple(k*x for x in a)


def mul(a, b):
    c = [0]*(PREC+1)
    terms = [(j,bj) for j,bj in enumerate(b) if bj]
    for i,ai in enumerate(a):
        if ai:
            for j,bj in terms:
                if i+j > PREC:
                    break
                c[i+j] += ai*bj
    return tuple(c)


def xmul(a):
    return (0,) + a[:-1]


def reciprocal(a):
    assert a[0] == 1
    b = [1]
    for i in range(1,PREC+1):
        b.append(-sum(a[j]*b[i-j] for j in range(1,i+1)))
    return tuple(b)


def fraction(y):
    # Nara is the ordinary Dyck excursion series by length and number of peaks.
    nara = ONE
    for _ in range(PREC//2+1):
        nara = add(ONE, xmul(xmul(mul(add(nara,scale(y-1,ONE)),nara))))
    s = xmul(nara)
    s2 = mul(s,s)
    inv = reciprocal(add(ONE,scale(-1,xmul(s))))
    h0 = scale(y, inv)
    q = scale(y,xmul(xmul(mul(inv,inv))))
    one_minus_s2_inv = reciprocal(add(ONE,scale(-1,s2)))
    lam = scale(y,mul(s,mul(one_minus_s2_inv,one_minus_s2_inv)))
    first = xmul(mul(h0,one_minus_s2_inv))
    c = [ZERO,first]
    qpow = ONE
    for _ in range(1,PREC+1):
        qpow = mul(qpow,q)
        odd = mul(lam,qpow)
        c.extend((mul(s2,odd),odd))
    moment = [ONE]
    levels = {0:ONE}
    for length in range(1,2*N+1):
        nxt = {}
        for height,weight in levels.items():
            if height+1 <= 2*N-length:
                nxt[height+1] = add(nxt.get(height+1,ZERO),weight)
            if height:
                dst = height-1
                nxt[dst] = add(nxt.get(dst,ZERO),mul(c[height],weight))
        levels = nxt
        if length%2 == 0:
            moment.append(levels[0])
    A = [ONE]+[xmul(mul(h0,m)) for m in moment]
    Q = [ONE]
    for h in range(1,N+2):
        correction = ZERO
        for k in range(h):
            correction = add(correction,mul(A[k],Q[h-1-k]))
        Q.append(add(A[h],scale(1-y,xmul(correction))))
    return {(n,h):Q[h+1][n+1] for n in range(N+1) for h in range(n+1)}


def path_counts(y):
    # State is height, downs owed, previous letter, fixed points.
    states = {(0,0,'-',0):1}
    result = defaultdict(int)
    for length in range(N+1):
        nxt = defaultdict(int)
        for (height,owed,prev,fixed),value in states.items():
            if height == 0:
                result[length,fixed] += value
            if height+1 <= N-length-1:
                nxt[height+1,owed,'U',fixed] += value
            if height:
                nxt[height-1,max(0,owed-1),'D',fixed] += value*(y if prev in ('U','H') else 1)
            if owed == 0 and height <= N-length-1:
                nxt[height,height,'H',fixed+1] += value*(y if prev == 'U' else 1)
        states = nxt
    return result


def involutions(n):
    p = [-1]*n
    positions = list(combinations(range(n),4))
    counts = defaultdict(int)
    def build():
        try:
            i = p.index(-1)
        except ValueError:
            if all(not (p[i] > max(p[j],p[k]) and p[l] < min(p[j],p[k]))
                   for i,j,k,l in positions):
                counts[sum(i==v for i,v in enumerate(p)),sum(v>w for v,w in zip(p,p[1:]))] += 1
            return
        p[i] = i
        build()
        p[i] = -1
        for j in range(i+1,n):
            if p[j] < 0:
                p[i],p[j] = j,i
                build()
                p[i],p[j] = -1,-1
    build()
    return counts


def singular_coefficients(h):
    # For each walk keep the number of paths and the summed weight exponent A.
    # r is its number of falls to ground and height j contributes floor(j/2)+1
    # at even j, floor(j/2) at odd j>1, and zero at j=1.
    states = {(0,0):(1,0)}
    for time in range(2*h):
        nxt = {}
        def put(key,n,a):
            old,total = nxt.get(key,(0,0))
            nxt[key] = old+n,total+a
        for (j,r),(n,a) in states.items():
            if j+1 <= 2*h-time-1:
                put((j+1,r),n,a)
            if j:
                exponent = j//2 + int(j%2==0)
                put((j-1,r+int(j==1)),n,a+exponent*n)
        states = nxt
    n1,a1=states[0,1]
    n2=states[0,2][0]
    assert n1 == comb(2*h-2,h-1)//h
    assert (h-2)*n1-2*a1+2*n2 == -(4**(h-1)//2)


def main():
    direct = [involutions(n) for n in range(11)]
    # In Q, the y-degree of each x coefficient is at most its x-degree.
    for y in range(N+2):
        formula,paths = fraction(y),path_counts(y)
        if y == 1:
            fraction_one = formula
        assert all(v==paths[key] for key,v in formula.items()), y
        for n,terms in enumerate(direct):
            for h in range(n+1):
                value = sum(k*y**d for (fixed,d),k in terms.items() if fixed==h)
                assert formula[n,h] == value, (n,h,y)
    for m in range((N-2)//2+1):
        central = comb(2*m,m)
        catalan = central//(m+1)
        next_catalan = comb(2*m+2,m+1)//(m+2)
        total = (2*m+1)*central
        assert total-fraction_one[2*m+2,2] == 2*4**m-6*central+3*catalan+next_catalan
    for h in range(2,42):
        singular_coefficients(h)
    assert sum(direct[10].values()) == 998
    print(f'All descent and fixed-point polynomials agree through length {N} at {N+2} integer arguments.')
    print('Direct enumeration of involutions agrees in every fixed-point and descent class through length 10.')
    print('The exact two-fixed-point complement agrees through length 24.')
    print('The two leading singular coefficients agree for every fixed-point count from 2 through 41.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    main()
