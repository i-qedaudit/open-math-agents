"""Check the tree congruence on the actual falling-factorial sums with arbitrary required pins."""
from collections import defaultdict
from functools import cache
from math import factorial, perm

from check_tree import coefficient, spider, spider_prediction


def all_joint_pins(q):
    m = 2*q-1
    full = (1 << m)-1
    totals = [0]*(1 << (m-1))
    @cache
    def height(mask):
        if not mask:
            return 0
        bit = mask & -mask
        return height(mask^bit) + bit.bit_length()-q
    @cache
    def suffix(mask):
        if mask == full:
            return {0: 1}
        choices = full ^ mask
        result = defaultdict(int)
        while choices:
            bit = choices & -choices
            choices ^= bit
            degree = height(mask)+bit.bit_length()
            if degree < q:
                continue
            coefficient = perm(degree, q)
            if (mask & (bit-1)).bit_count() % 2:
                coefficient = -coefficient
            more = mask | bit
            mark = 1 << mask.bit_count() if degree == q and more != full else 0
            for rest, count in suffix(more).items():
                result[mark | rest] += coefficient*count
        return result
    for mask, weight in suffix(0).items():
        totals[mask] = weight
    for i in range(m-1):
        bit = 1 << i
        for mask in range(len(totals)):
            if not mask & bit:
                totals[mask] += totals[mask | bit]
    return totals


if __name__ == "__main__":
    for q,p in ((2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3)):
        m = 2*q-1
        total = all_joint_pins(q)
        denominator = factorial(q)**m
        for mask,value in enumerate(total):
            cuts = [0] + [k for k in range(1,m) if mask & (1 << (k-1))] + [m]
            lengths = [j-i for i,j in zip(cuts,cuts[1:])]
            h,remainder = divmod(value,denominator)
            assert remainder == 0
            assert (h-spider_prediction(lengths)) % p == 0, (q,lengths,h)
            if q <= 3:
                assert h == coefficient(spider(reversed(lengths))), (q,lengths,h)
        print(f"q={q}: checked {len(total)} joint pins in the original weighted sum", flush=True)
