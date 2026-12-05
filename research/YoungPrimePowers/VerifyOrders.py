"""Run the prime-power and mixed-order classifications and check their finite leaves."""

from concurrent.futures import ThreadPoolExecutor
from math import isqrt
from pathlib import Path
import argparse
import ast
import re
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geometry", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    primes = [p for p in range(3, 48, 2) if all(p % d for d in range(2, isqrt(p) + 1))]
    orders = set()
    for p in primes:
        n = p
        while n <= 1300:
            orders.add(n)
            n *= p
    if len(orders) != 31:
        raise ArithmeticError("Incomplete finite list")
    fields = subprocess.check_output(
        [str(args.geometry.resolve()), *map(str, sorted(orders))], text=True
    )
    if fields != (source / "small-power-geometry.txt").read_text():
        raise ArithmeticError("The exact polygon census differs from its certificate")
    if [int(line.split()[0]) for line in fields.splitlines()] != sorted(orders):
        raise ArithmeticError("Missing finite polygon")
    print(
        "Exact projective geometry verified for all",
        len(orders),
        "small prime powers through",
        max(orders),
        flush=True,
    )

    def run(job):
        filename, p = job
        result = subprocess.check_output(
            [sys.executable, str(source / filename), str(p)], text=True
        ).strip()
        if filename == "PrimePowers.py":
            match = re.fullmatch(
                r"p (\d+) systems (\d+) nodes \[.*?\] finite (\d+) largest tested (\d+) small orders (\[.*?\]) bad \[\] generic 0",
                result,
            )
            if not match or int(match[1]) != p or not set(ast.literal_eval(match[5])) <= orders:
                raise ArithmeticError(f"Unverified finite leaf at {p}")
        else:
            match = re.fullmatch(
                r"(\d+) systems (\d+) support bound (\d+) branch primes \[\] line primes \[\] generic 0 dims \[.*?\]",
                result,
            )
            if not match or int(match[1]) != p or int(match[3]) > 100:
                raise ArithmeticError(f"Unverified mixed order at {p}")
        if int(match[2]) != {3: 1720, 5: 2424}.get(p, 120):
            raise ArithmeticError(f"Missing binary templates at {p}")
        return result

    jobs = [(file, p) for p in primes for file in ("PrimePowers.py", "MixedSearch.py")]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for result in pool.map(run, jobs):
            print(result, flush=True)
    print("All 14 prime-power searches and 14 mixed-order searches passed.")


if __name__ == "__main__":
    main()
