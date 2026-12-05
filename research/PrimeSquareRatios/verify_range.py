"""Recompute the finite part of the prime-ratio result with Python 3 and a C++17 compiler."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
from math import isqrt
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

TABLE_URL = "https://sweet.ua.pt/tos/gaps/t0.txt.gz"
TABLE_SHA256 = "7227a85c31cbfc16e4bbd5588d4b3bb1a9c11e360d558745cc55e73b9f5d11b7"
FIRST_CUT = 80_873_624_627_234_849
SECOND_CUT = 352_521_223_451_364_323
LIMIT = 4 * 10**18
EXCEPTION = (11, 13, 31, 37, -9)


def check_records(data):
    if hashlib.sha256(data).hexdigest() != TABLE_SHA256:
        raise ValueError("prime-gap table has a different digest")
    records = {}
    for line in gzip.decompress(data).decode("latin-1").splitlines():
        match = re.fullmatch(r"\s*(\d+)\*?\s+(\d+)\*?\s+([1-9]\d*)\s+.*", line)
        if match:
            gap, earliest, _ = map(int, match.groups())
            if gap in records:
                raise ValueError("duplicate gap")
            records[gap] = earliest
    if records.get(1220) != FIRST_CUT or records.get(1328) != SECOND_CUT:
        raise ValueError("record starting primes do not match")
    bands = (FIRST_CUT - 1, SECOND_CUT - 1, LIMIT)
    maxima = [max(gap for gap, first in records.items() if first <= end) for end in bands]
    if maxima != [1198, 1272, 1476]:
        raise ValueError(f"unexpected gap bounds {maxima}")
    if not (1272**6 < 64 * FIRST_CUT and 1476**6 < 64 * SECOND_CUT):
        raise ArithmeticError("the large-gap inequalities failed")
    print("Prime-gap table matches its digest. The three maxima are", *maxima, flush=True)


def check_first_prime(max_gap):
    # If p=2, |2H-q|<2H gives q<4H, so Q=q+H<5H.
    limit = 5 * max_gap
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            for multiple in range(p*p, limit + 1, p):
                prime[multiple] = 0
    primes = [p for p in range(3, limit + 1) if prime[p]]
    for q, Q in zip(primes, primes[1:]):
        for k in range(-3, 5):
            if (k + 9) * (k + q*q) == (k + Q*Q) * (k + 4):
                raise ArithmeticError(f"unexpected collision with p=2 at {(q, Q, k)}")
    print(f"Checked p=2 for q+H through {limit}.", flush=True)


def check_odd_gaps(executable, jobs):
    # Give each worker small independent ranges. pool.map preserves their order.
    parts = [(lo, min(lo + 11, 599)) for lo in range(2, 600, 12)]

    def search(part):
        lo, hi = part
        output = subprocess.check_output([str(executable), str(lo), str(hi)], text=True)
        lines = output.splitlines()
        words = lines[-1].split()
        if len(words) != 7 or words[:3] != ["range", str(lo), str(hi)]:
            raise ValueError(f"missing summary for {lo}..{hi}")
        counts = tuple(map(int, words[3:]))
        hits = []
        for line in lines[:-1]:
            fields = line.split()
            if len(fields) != 6 or fields[0] != "hit":
                raise ValueError(f"unrecognized line {line!r}")
            hits.append(tuple(map(int, fields[1:])))
        if counts[-1] != len(hits):
            raise ValueError(f"inconsistent hit count for {lo}..{hi}")
        return counts, hits

    totals = [0] * 4
    all_hits = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for (lo, hi), (counts, hits) in zip(parts, pool.map(search, parts)):
            totals = [old + new for old, new in zip(totals, counts)]
            all_hits.extend(hits)
            print(f"Half gaps {lo}..{hi} complete", flush=True)
    if all_hits != [EXCEPTION]:
        raise ArithmeticError(f"unexpected set of collisions {all_hits}")
    print("Parameter triples, candidates, integral in range, hits:", *totals, flush=True)
    print("Unique collision (p,P,q,Q,k):", *EXCEPTION, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="local copy of t0.txt.gz")
    parser.add_argument("--jobs", type=int, default=1, help="number of parallel search processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.table is None:
        with urlopen(TABLE_URL, timeout=30) as response:
            data = response.read()
    else:
        data = args.table.read_bytes()
    check_records(data)
    check_first_prime(1476)
    source = Path(__file__).resolve().with_name("gap_search.cpp")
    with TemporaryDirectory() as tmp:
        executable = Path(tmp) / "gap_search"
        subprocess.run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(executable)], check=True)
        check_odd_gaps(executable, args.jobs)
    print("Verified for every later starting prime q <= 4 * 10^18.", flush=True)


if __name__ == "__main__":
    main()
