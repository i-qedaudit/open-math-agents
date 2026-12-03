"""Compare the first measurement row with a direct search using integer powers."""
from pathlib import Path
import json
import sys

report = json.loads(Path(sys.argv[1]).read_text().splitlines()[0])
assert report["cutoff"] == 1_000
length_only = 0
leading = [0] * 10
trailing_zero = [0] * 10
for d in range(10, 1_001):
    lower, upper = 10 ** (d - 1), 10 ** d
    n, s = 1, 0
    while n < lower:
        n *= d
        s += 1
    if n >= upper:
        continue
    assert n * d >= upper
    length_only += 1
    if n % 9 == s % 9:
        first = int(str(n)[0])
        leading[first] += 1
        if n % 10 == 0:
            trailing_zero[first] += 1
assert length_only == report["length_only"]
assert leading[1:] == report["leading"] and sum(leading) == report["length_and_mod9"]
assert trailing_zero[1:] == report["trailing_zero_leading"]
print("Exact powers reproduce the first row, including both digit distributions.")
