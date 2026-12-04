"""Independent decimal remainder search and an exhaustive short-word check."""
from collections import deque


def least_binary_multiple(modulus):
    """Visit remainder states in order of word length, then lexicographically."""
    root = 1 % modulus
    parent = {root: (-1, 1)}
    queue = deque([root])
    while 0 not in parent:
        state = queue.popleft()
        for digit in (0, 1):
            child = (10 * state + digit) % modulus
            if child not in parent:
                parent[child] = (state, digit)
                queue.append(child)
    digits = []
    state = 0
    while state >= 0:
        state, digit = parent[state]
        digits.append(str(digit))
    return int("".join(reversed(digits)))


def binary_numbers(length):
    layer = [1]
    for _ in range(length):
        yield from layer
        layer = [10 * x + d for x in layer for d in (0, 1)]


def check():
    for h in range(1, 7):
        base = 10**h
        expected = (base**2 - 9) * ((base**2 - 1) // 9)
        assert str(expected) == "1" * (2 * h - 1) + "0" * (2 * h) + "1"
        for n in (base - 3, base + 3):
            assert least_binary_multiple(n) == expected
        if h <= 4:
            possible = [x for x in binary_numbers(4 * h)
                        if x % (base - 3) == 0 or x % (base + 3) == 0]
            assert possible == [expected]
        print(f"h = {h}, both least multiples are {expected}")


if __name__ == "__main__":
    check()
