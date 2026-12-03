"""Compare the formulas with orbits of literal digit-rearrangement subtraction."""

from itertools import count


def digits(x, base, width=None):
    word = []
    while x or (width is not None and len(word) < width):
        x, digit = divmod(x, base)
        word.append(digit)
    return word


def value(word, base):
    x = 0
    for digit in word:
        x = x * base + digit
    return x


def subtract(x, base, width=None):
    word = sorted(digits(x, base, width))
    return value(reversed(word), base) - value(word, base)


def return_time(base, width):
    start = base ** (width - 1) - 1
    seen = {start}
    x = start
    for steps in count(1):
        x = subtract(x, base, width)
        if x in seen:
            return steps if x == start else 0
        seen.add(x)


def signed_order(base):
    modulus = base + 1
    residue = 1
    for exponent in count(1):
        residue = 2 * residue % modulus
        if residue in (1, modulus - 1):
            return exponent


def two_digit_count(base):
    if base % 2 == 0:
        return 2 * signed_order(base) * (base - 2) + base
    modulus = base + 1
    power_of_two = modulus & -modulus
    if power_of_two == modulus:
        return base * (base - 1)
    return (power_of_two + 2) * (base - 2) + 2


def predicted_count(base, width):
    if width == 1:
        return base - 1
    if width == 2:
        return two_digit_count(base)
    if (base, width) == (3, 3):
        return 18
    return (2 * base - 3) * width + base - 1


def zero_basin(base, limit):
    """Memoize exact orbits using the ordinary digits of every starting integer."""
    reaches = {0: True}
    for x in range(1, limit):
        path = set()
        while x not in reaches and x not in path:
            path.add(x)
            x = subtract(x, base)
        reaches.update(dict.fromkeys(path, reaches.get(x, False)))
    return reaches


def check():
    pairs = inputs = 0
    for base in range(2, 257):
        width = 2
        while base ** (width + 1) <= 180_000:
            width += 1
        top = base ** width
        reaches = zero_basin(base, top)
        for n in range(1, width + 1):
            lo, hi = base ** (n - 1), base ** n
            total = sum(reaches[x] for x in range(lo, hi))
            assert total == predicted_count(base, n), (base, n, total)
            if n >= 3 and (base, n) != (3, 3):
                for x in range(lo, hi):
                    word = sorted(digits(x, base))
                    median = word[n // 2]
                    near = sum(abs(d - median) for d in word) <= 1
                    assert reaches[x] == near, (base, n, x)
            expected = 0
            if n == 2 and base % 2 == 0:
                expected = signed_order(base)
            elif n >= 2 and base == 2:
                expected = 1
            elif (base, n) == (3, 3):
                expected = 2
            if n >= 2:
                assert return_time(base, n) == expected, (base, n)
            pairs += 1
        inputs += top - 1
    print(f"Verified {inputs:,} positive integers over {pairs} base and width pairs.")


if __name__ == "__main__":
    check()
