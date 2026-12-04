"""Compare the cumulative-rank transition with direct sorted subtraction.

Histograms count digits 0 through b-1. The ordinary expansion of zero is
empty. Under the fixed-width convention, every input and output has the specified width.
"""
from itertools import accumulate, combinations_with_replacement
from random import Random


def histogram(word, base):
    counts = [0] * base
    for digit in word:
        counts[digit] += 1
    return tuple(counts)


def from_digits(base, word):
    value = 0
    for digit in word:
        value = value * base + digit
    return value


def digits(base, value):
    result = []
    while value:
        value, digit = divmod(value, base)
        result.append(digit)
    return result


def rank_transition(counts, *, padded=False):
    base = len(counts)
    width = sum(counts)
    prefix = (0, *accumulate(counts))
    gaps = [0] * base
    for left in range(base - 1):
        for right in range(left + 1, base):
            low_rank = max(prefix[left], width - prefix[right + 1])
            high_rank = min(prefix[left + 1], width - prefix[right])
            gaps[right - left] += max(0, high_rank - low_rank)
    sizes = [d for d in range(base) if gaps[d]]
    pair_count = sum(gaps)
    if not sizes:
        return (width if padded else 0,) + (0,) * (base - 1)
    result = [0] * base
    result[-1] = width - 2 * pair_count
    for d in sizes:
        result[d] += gaps[d]
        result[base - 1 - d] += gaps[d]
    small, large = sizes[0], sizes[-1]
    result[small] -= 1
    result[small - 1] += 1
    result[base - 1 - large] -= 1
    result[base - large] += 1
    assert min(result) >= 0 and sum(result) == width
    if not padded and pair_count == 1 and large == 1:
        assert result[0] >= 1
        result[0] -= 1
    return tuple(result)


def subtract_transition(counts, *, padded=False):
    base = len(counts)
    word = [d for d, count in enumerate(counts) for _ in range(count)]
    value = from_digits(base, reversed(word)) - from_digits(base, word)
    result = digits(base, value)
    if padded:
        result += [0] * (len(word)-len(result))
    return histogram(result, base)


def check_transition(counts):
    for padded in (False, True):
        assert rank_transition(counts, padded=padded) == subtract_transition(counts, padded=padded), (counts,padded)


def canonical_cycle(states):
    start = states.index(min(states))
    return tuple(states[start:] + states[:start])


def cycles(successor):
    """Extract cycles up to cyclic rotation from a finite partial graph."""
    done = set()
    result = set()
    for start in successor:
        node = start
        trace = {}
        while node in successor and node not in done and node not in trace:
            trace[node] = len(trace)
            node = successor[node]
        if node in trace:
            cycle = list(trace)[trace[node]:]
            assert len(cycle) == len(set(cycle))
            result.add(canonical_cycle(cycle))
        done.update(trace)
    return result


def main():
    checked = 0
    for base in range(2, 13):
        check_transition((0,) * base)
        for width in range(1, 9):
            for word in combinations_with_replacement(range(base), width):
                counts = histogram(word, base)
                check_transition(counts)
                checked += 1
    print(f"Both conventions agree with direct subtraction on {checked:,} histograms.")
    rng = Random(37206)
    for base in range(2, 33):
        for _ in range(96):
            counts = tuple(rng.randrange(75) for _ in range(base))
            check_transition(counts)
    print("Random checks covered 2,976 wider histograms in bases 2 through 32.")
    for base in range(2, 33):
        for low in range(base - 1):
            for a, b in ((193, 0), (1, 492), (37, 261), (1, 1)):
                counts = [0] * base
                counts[low], counts[low + 1] = a, b
                check_transition(counts)
    print("Leading-zero and repeated-pair checks covered all adjacent digit pairs through base 32.")
    graphs = 0
    cycle_count = 0
    padded_count = 0
    for base in range(2, 9):
        for width in range(1, 6):
            hist_edges = {}
            padded_hist_edges = {}
            for word in combinations_with_replacement(range(base), width):
                counts = histogram(word, base)
                target = rank_transition(counts)
                hist_edges[counts] = target if sum(target) == width else None
                padded_hist_edges[counts] = rank_transition(counts, padded=True)
            lower_bound = base ** (width - 1)
            integer_edges = {}
            padded_edges = {}
            encoded_word = {}
            for n in range(base**width):
                expansion = digits(base, n)
                word = sorted(expansion + [0] * (width-len(expansion)))
                encoded_word[n] = histogram(word, base)
                successor = from_digits(base, reversed(word)) - from_digits(base, word)
                padded_edges[n] = successor
                if n >= lower_bound:
                    integer_edges[n] = successor if successor >= lower_bound else None
            ordinary_cycles = cycles(integer_edges)
            encoded = {canonical_cycle([histogram(digits(base, x), base) for x in orbit])
                       for orbit in ordinary_cycles}
            assert all(len({histogram(digits(base, x), base) for x in orbit}) == len(orbit)
                       for orbit in ordinary_cycles)
            assert len(encoded) == len(ordinary_cycles) and encoded == cycles(hist_edges), (base, width)
            padded_cycles = cycles(padded_edges)
            padded_encoded = {canonical_cycle([encoded_word[n] for n in orbit]) for orbit in padded_cycles}
            assert all(len({encoded_word[n] for n in orbit}) == len(orbit) for orbit in padded_cycles)
            assert len(padded_encoded) == len(padded_cycles) and padded_encoded == cycles(padded_hist_edges)
            padded_count += len(padded_encoded)
            cycle_count += len(encoded)
            graphs += 1
    print(f"Matched {cycle_count} ordinary and {padded_count} fixed-width cycles up to rotation over {graphs} base-width pairs.")
    for width in range(1, 257):
        hist_edges = {}
        for n0 in range(width+1):
            h = (n0, width-n0)
            target = rank_transition(h)
            hist_edges[h] = target if sum(target) == width else None
        expected = {((t, width-t),) for t in range(2, width//2+1)}
        assert cycles(hist_edges) == expected
        padded_edges = {h: rank_transition(h, padded=True) for h in hist_edges}
        padded_fixed = {((t,width-t),) for t in range(1,width//2+1)} | {((width,0),)}
        assert cycles(padded_edges) == padded_fixed
    print("The binary fixed-point formulas agree for both conventions at widths 1 through 256.")


if __name__ == "__main__":
    main()
