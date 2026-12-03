"""Cross-check scan output against an independent sieve and the published OEIS terms."""
from collections import Counter
from math import isqrt
from pathlib import Path
import json
import sys

report_file, oeis_file = map(Path, sys.argv[1:])
report = json.loads(report_file.read_text().splitlines()[-1])
limit = 230_000
is_prime = bytearray(b"\1") * (limit + 1)
is_prime[:2] = b"\0\0"
for divisor in range(2, isqrt(limit) + 1):
    if is_prime[divisor]:
        first = divisor * divisor
        is_prime[first::divisor] = b"\0" * ((limit - first) // divisor + 1)
primes = [n for n, prime in enumerate(is_prime) if prime]
reference = dict(
    tuple(map(int, line.split()))
    for line in oeis_file.read_text().splitlines()
    if line.strip() and not line.startswith("#")
)
assert sorted(reference) == list(range(1, 10_001))

raw = Counter()
actual = Counter()
wraps = []
minima = {}
ties = []
ahead_120 = []
ahead_240 = []
def observe(name, value, n):
    if name not in minima or value < minima[name][0]:
        minima[name] = (value, n)

end = 20_000
for n in range(1, end + 1):
    p, r, q = primes[n-1:n+2]
    value = (p * r) % q
    gap_product = (q - p) * (q - r)
    assert value == gap_product % q
    if n in reference:
        assert value == reference[n]
    if value != gap_product:
        wraps.append(n)
    raw[gap_product] += 1
    actual[value] += 1
    if n == 1:
        continue
    good = max((v for k, v in actual.items() if k % 120 == 0), default=0)
    bad = max(v for k, v in actual.items() if k % 120 != 0)
    raw_bad = max(v for k, v in raw.items() if k % 120 != 0)
    other = max((v for k,v in actual.items() if k % 120 == 0 and k not in (120, 240)), default=0)
    observe("actual", good - bad, n)
    observe("raw", raw[120] - raw_bad, n)
    observe("other", max(actual[120], actual[240]) - other, n)
    if actual[120] == actual[240]:
        ties.append(n)
    elif actual[120] > actual[240]:
        ahead_120.append(n)
    else:
        ahead_240.append(n)

assert (report["min_actual_margin"],report["min_actual_at"]) == minima["actual"]
assert (report["min_raw120_margin"],report["min_raw120_at"]) == minima["raw"]
assert (report["min_other_multiple_margin"],report["min_other_multiple_at"]) == minima["other"]
assert report["first_tie_120_240"] == ties[0] and report["last_tie_120_240"] == ties[-1]
assert report["last_120_ahead"] == max(ahead_120, default=0)
assert report["first_240_ahead"] == min(ahead_240, default=0)
assert report["wraps"] == len(wraps) and report["last_wrap"] == wraps[-1]
assert report["n"] == end and report["third_prime"] == primes[end+1]
assert (report["count120"],report["count240"]) == (actual[120],actual[240])
assert (report["good_frequency"],report["bad_frequency"]) == (actual[report["good_leader"]],actual[report["bad_leader"]])
print("Matched 10,000 OEIS terms and the extrema over 19,999 prefixes. Wrap indices:", wraps)
