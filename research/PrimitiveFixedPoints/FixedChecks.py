"""Independently check the counterexamples by ordinary positional subtraction."""
from collections import Counter
from itertools import accumulate
from math import gcd


def subtract_digits(word, base):
    """Return the ordinary most-significant-first expansion after a Kaprekar step."""
    small = sorted(word)
    result = []
    borrow = 0
    for left, right in zip(small, reversed(small)):
        digit = left - right - borrow
        if digit < 0:
            result.append(digit + base)
            borrow = 1
        else:
            result.append(digit)
            borrow = 0
    assert borrow == 0
    while result and result[-1] == 0:
        result.pop()
    return result[::-1]


def positional_value(word, base):
    value = 0
    for digit in word:
        value = base * value + digit
    return value


def checked_word(counts):
    base = len(counts)
    source = [d for d, count in enumerate(counts) for _ in range(count)]
    word = subtract_digits(source, base)
    assert word and word[0] == base - 1
    assert len(word) == len(source)
    assert Counter(word) == Counter(source)
    assert subtract_digits(word, base) == word
    if len(word) <= 128:
        assert positional_value(word, base) == (
            positional_value(source[::-1], base) - positional_value(source, base)
        )
    assert counts[0] == 1 and counts[-1] > counts[0]
    assert all(c > 0 for c in counts)
    assert gcd(*counts[1:-1], counts[-1] - 1) == 1
    return word


def family_counts(a, t, c):
    maximum = a * t
    return [1] + [
        1 + c if j < maximum and j % a == 0 else 2
        for j in range(1, maximum + 1)
    ]


def examples():
    alphabet = "0123456789ABC"
    expected = [
        (0, "CBA98765320CBA976543211", 41463947732665589684233968),
        (1, "CBA987654320CBA9876543211", 7007407167541352661405526224),
        (2, "CBA9876544320CBA98876543211", 1184251811323859883691080756048),
    ]
    for c, expected_word, expected_value in expected:
        counts = family_counts(4, 3, c)
        word = checked_word(counts)
        assert "".join(alphabet[d] for d in word) == expected_word
        assert positional_value(word, 13) == expected_value
        assert len(word) == 23 + 2 * c
        if c == 0:
            prefix = list(accumulate(counts))
            suffix = list(accumulate(counts[::-1]))[::-1]
            assert prefix[4] == suffix[9] == 8


def family_checks():
    checked = short = 0
    bases = set()
    for base in range(3, 514, 2):
        maximum = base - 1
        for t in range(3, maximum + 1, 2):
            if maximum % t:
                continue
            a = maximum // t
            for c in (0, 1, 2, 3, 5, 9):
                counts = family_counts(a, t, c)
                word = checked_word(counts)
                assert len(word) == 2 * maximum + 1 - (t - 1) + c * (t - 1)
                if c == 0:
                    i, j = a, maximum + 1 - a
                    assert i < j
                    assert sum(counts[:i + 1]) == sum(counts[j:]) == 2 * a
                    assert len(word) < 2 * base - 1
                    short += 1
                bases.add(base)
                checked += 1
    print(f"Ordinary digit subtraction verified {checked:,} fixed profiles across {len(bases)} odd bases.")
    print(f"Verified both cumulative sums and the shorter width for {short} divisor choices.")


if __name__ == "__main__":
    examples()
    family_checks()
