"""A conductor sieve on a two-dimensional torsion chart with a cyclotomic offset."""

from collections import Counter
from functools import cache
from math import gcd
from flint import nmod_mpoly_ctx, nmod_poly

from BalancedMedians import bezout
from FactorLines import field
from Conductors import relative_orders


def surviving_orders(poly, d, cutoff, ell):
    """Strip roots of each order after its proper divisors have been stripped."""
    lo = min(poly)
    high = max(poly)
    f = nmod_poly([poly.get(i, 0) for i in range(lo, high + 1)], ell)
    choices = relative_orders(d, f.degree(), cutoff)
    if choices and choices[-1] >= ell:
        return None
    _, pieces = f.factor_squarefree()
    left = nmod_poly([1], ell)
    for part, _ in pieces:
        left *= part
    x = nmod_poly([0, 1], ell)
    answer = []
    for n in choices:
        if left.degree() < 1:
            break
        common = left.gcd(x.pow_mod(n, left) - 1)
        if common.degree() > 0:
            answer.append(n)
            left, remainder = divmod(left, common)
            if remainder:
                raise ArithmeticError("Inexact conductor sieve division")
    return answer


def axes(slopes):
    """Try integral changes of variables with small coordinate widths."""
    directions = {(1, 0), (0, 1)}
    for i, (x, y) in enumerate(slopes):
        for a, b in slopes[:i]:
            u, v = y - b, a - x
            g = gcd(u, v)
            if g == 0:
                continue
            if u < 0 or (u == 0 and v < 0):
                g = -g
            directions.add((u // g, v // g))
    scored = []
    for u, v in directions:
        g, a, b = bezout(u, v)
        if g != 1:
            raise ArithmeticError("Nonprimitive projection")
        along = [u * x + v * y for x, y in slopes]
        across = [a * y - b * x for x, y in slopes]
        first = max(along) - min(along)
        second = max(across) - min(across)
        if first and second:
            scored.append((first * second, first, u, v, -b, a))
    return sorted(scored)


@cache
def plane_conditions(d, cutoff, items):
    slopes = sorted({xy for (xy, _), _ in items})
    if len(slopes) < 2:
        return None
    ell, powers = field(d) if d > 1 else (1000000007, (1,))
    ring = nmod_mpoly_ctx.get(("y", "x"), ell)
    for _, width, u, v, w, z in axes(slopes)[:3]:
        co = [(u * i + v * j, w * i + z * j, h, c) for ((i, j), h), c in items]
        low_t = min(t for t, x, h, c in co)
        low_x = min(x for t, x, h, c in co)
        first, second = Counter(), Counter()
        for t, x, h, c in co:
            t -= low_t
            x -= low_x
            first[t, x] += c * powers[h]
            second[2 * t, 2 * x] += c * powers[2 * h % d]
        first = ring.from_dict({e: c % ell for e, c in first.items()})
        second = ring.from_dict({e: c % ell for e, c in second.items()})
        if first.degrees()[0] != width or second.degrees()[0] != 2 * width:
            continue
        resultant = first.resultant(second, 0)
        if not resultant:
            continue
        poly = {int(e[1]): int(c) for e, c in resultant.to_dict().items()}
        orders_found = surviving_orders(poly, d, cutoff, ell)
        if orders_found is not None:
            return tuple(((-v, u), n) for n in orders_found)
    return None
