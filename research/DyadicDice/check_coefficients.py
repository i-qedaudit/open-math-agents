"""Independent exact-integer checks for the central coefficients of products of dice."""
from itertools import combinations_with_replacement
from math import comb


def center(faces, power):
    """Multiply by each uniform face polynomial using a moving sum, up to the middle term."""
    middle = sum(b - 1 for b in faces) * power // 2
    coefficients = [1]
    for _ in range(power):
        for b in faces:
            degree = min(middle, len(coefficients) - 1 + b - 1)
            result = []
            window = 0
            for j in range(degree + 1):
                if j < len(coefficients):
                    window += coefficients[j]
                if 0 <= j - b < len(coefficients):
                    window -= coefficients[j - b]
                result.append(window)
            coefficients = result
    return coefficients[middle]


def single_center(b, power):
    """Extract the central coefficient from (1-x^b)^power/(1-x)^power."""
    middle = power * (b - 1) // 2
    return sum((-1)**j * comb(power, j) * comb(middle - b*j + power - 1, power - 1)
               for j in range(middle // b + 1))


def valuation(value):
    value = abs(value)
    assert value
    return (value & -value).bit_length() - 1


def check():
    for faces in range(1, 129):
        coefficient = center([faces], 2)
        assert coefficient == faces
        holds = valuation(coefficient) == (faces - 1).bit_count()
        assert holds == (faces.bit_count() == 1)
    print("Checked the two-dice classification at all 128 face counts from 1 through 128.")

    checks = 0
    for length in range(4):
        for faces in combinations_with_replacement((1, 2, 4, 8, 16), length):
            width = sum(b - 1 for b in faces)
            for r in range(1, 5):
                for t in range(4):
                    power = (1 << r) * t
                    middle = width * power // 2
                    coefficient = center(faces, power)
                    bits = middle.bit_count()
                    assert valuation(coefficient) == bits
                    assert (coefficient - comb(2*middle, middle)) % (1 << (bits + r)) == 0
                    checks += 1
    print(f"Checked positivity, valuation and congruence for {checks} mixed-dice cases.")

    small = center([4, 8], 2)
    assert small == 108 and comb(20, 10) == 184756
    assert valuation(small - 184756) == (10).bit_count() + 1
    for r in range(2, 10):
        b = 1 << r
        middle = b * (b - 1) // 2
        coefficient = single_center(b, b)
        if r <= 5:
            assert coefficient == center([b], b)
        assert valuation(coefficient - comb(2*middle, middle)) == middle.bit_count() + r
    print("Confirmed sharpness at every order from 1 through 9 with exact integer coefficients.")


if __name__ == "__main__":
    check()
