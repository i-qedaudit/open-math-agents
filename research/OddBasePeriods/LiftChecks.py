"""Check odd base multipliers against subtraction with a separate borrow at every digit."""

from collections import Counter
from itertools import combinations_with_replacement


def step(base, digits):
    ordered = sorted(digits)
    out, carry = [], 0
    for lo, hi in zip(ordered, reversed(ordered)):
        carry, digit = divmod(lo - hi + carry, base)
        out.append(digit)
    assert carry == 0
    return tuple(reversed(out))


def frame(max_digit, s, core):
    return (0,) * s + tuple(core) + (max_digit,) * s


def layers(max_digit, t, core):
    return tuple(j * max_digit + r for j in range(t) for r in core)


def reduced(max_digit, core):
    return tuple(sorted((b - a - 1) % max_digit + 1 for a, b in zip(core, reversed(core))))


def check_steps():
    comparisons = 0
    cores = 0
    for mx in range(2, 8):
        for length in range(2, 9):
            for core in combinations_with_replacement(range(1, mx + 1), length):
                diffs = tuple(b-a for a, b in zip(core, reversed(core)))
                if 1 not in diffs:
                    continue
                cores += 1
                next_core = reduced(mx, core)
                for s in (1, 2):
                    for t in (1, 3, 5, 7):
                        top = mx * t
                        word = step(top + 1, frame(top, s, layers(mx, t, core)))
                        assert word[0] == top
                        assert Counter(word) == Counter(frame(top, s, layers(mx, t, next_core)))
                        comparisons += 1
    return cores, comparisons


def check_orbit(mx, t, rows):
    top = mx * t
    words = [step(top + 1, frame(top, 1, layers(mx, t, core))) for core in rows]
    assert len(set(words)) == len(words)
    assert all(w[0] == top for w in words)
    assert all(step(top + 1, w) == words[(i + 1) % len(words)] for i, w in enumerate(words))


def check_families():
    count = 0
    for t in range(1, 20, 2):
        for k in range(1, 11):
            mass = 2 ** k + 1
            tri = [(1,) * 2 ** i + (2,) * (mass - 2 ** i) for i in range(1, k + 1)]
            check_orbit(2, t, tri)
            if k == 1:
                five = [(2, 2, 1)]
            elif k == 2:
                five = [(2, 4, 5), (3, 6, 1)]
            else:
                q = 2 ** (k - 2)
                five = [(2 ** i, 2 ** i, mass - 3 * 2 ** i) for i in range(1, k - 1)]
                five += [(2*q - 1, 2, 1), (2, mass - 5, 1)]
            check_orbit(4, t, [(1,)*a + (2,)*b + (3,)*a + (4,)*c for a,b,c in five])
            count += 2
    return count


def check_universal(base, m):
    maximum = base - 1
    core_max = maximum & -maximum
    t = maximum // core_max
    v = core_max.bit_length() - 1
    q = 2 ** m
    mass = core_max * q + 1
    k = m + v
    counts = [2] * (core_max - 1) + [mass - 2 * (core_max - 1)]
    core = tuple(j for j, count in enumerate(counts, 1) for _ in range(count))
    first = step(base, frame(maximum, 1, layers(core_max, t, core)))
    word = first
    for i in range(1, k + 1):
        assert word[0] == maximum and len(word) == t * (2 ** k + 1) + 2
        word = step(base, word)
        assert (word == first) == (i == k), (base, k, i)
    return k


if __name__ == "__main__":
    n, m = check_steps()
    print(f"Literal subtraction verified {m:,} lifted steps from {n:,} eligible sorted cores.")
    print(f"Literal integer digits verified {check_families()} cycles across the ternary and quinary lifts.")
    probes = [(base, m) for base in range(3, 258, 2) for m in range(1, 8)]
    probes += [(t * 2**v + 1, m) for v in range(9, 15) for t in (1, 3) for m in (1, 2)]
    steps = sum(check_universal(base, m) for base, m in probes)
    print(f"Verified {len(probes):,} exact periods of ordinary integer cycles in the all-odd-base family, totaling {steps:,} return steps.")
