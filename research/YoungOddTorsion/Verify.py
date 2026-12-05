"""Run the torsion searches and the independent finite-field geometry checks."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import re
import subprocess
import sys

from flint import __version__ as flint_version

from Conductors import SMALL_LIMIT, prior_family, relative_orders
from FactorLines import orders, phi

SOURCE = Path(__file__).resolve().parent
RANGES = ((0, 10), (10, 17), (17, 23), (23, 30))


def python_file(name, *args):
    return subprocess.check_output([sys.executable, str(SOURCE / name), *map(str, args)], text=True)


def verify_conductors():
    for den in (1, 7, 11, 13, 49, 77, 91):
        for span in (1, 9, 22, 25, 44):
            expected = {
                n for n in orders(7, span * phi(den)) if phi(lcm(n, den)) <= span * phi(den)
            }
            if set(relative_orders(den, span, 7)) != expected:
                raise ArithmeticError(
                    "Relative conductor enumeration disagrees with the degree bound"
                )
    primes = [p for p in range(3, 101, 2) if all(p % d for d in range(2, isqrt(p) + 1))]
    rough_density = prod(Fraction(p - 1, p) for p in primes)
    density = Fraction(8, 15) + Fraction(3, 4) * rough_density
    if not Fraction(7138092690, 10**10) < density < Fraction(7138092691, 10**10):
        raise ArithmeticError("Incorrect density interval")
    print(f"Relative density of the combined families among odd orders: {density}.")


def finite_polygons(geometry):
    targets = [n for n in range(7, SMALL_LIMIT + 1, 2) if gcd(n, 15) == 1 and not prior_family(n)]
    data = subprocess.check_output([str(geometry), *map(str, targets)], text=True)
    if data != (SOURCE / "small-composite-geometry.txt").read_text():
        raise ArithmeticError("The complete small-order geometry differs from its certificate")
    if [int(line.split()[0]) for line in data.splitlines()] != targets:
        raise ArithmeticError("Incomplete set of small composite orders")
    return f"Full projective geometry checked at {len(targets)} additional orders through {max(targets)}.\n"


def classify_range(start, stop, line_audit, build):
    output = build / f"charts-{start}-{stop}"
    run = python_file("TorsionSearch.py", 7, start, stop, output)
    ids = [int(i) for i in re.findall(r"^Chart (\d+):", run, re.M)]
    if ids != list(range(start, stop)):
        raise ArithmeticError("The search omitted a matching chart")
    audit = subprocess.check_output(
        [str(line_audit), str(output / "parameters.bin"), str(output / "lines.bin")], text=True
    )
    if not re.fullmatch(r"verified lines \d+ residual tuples \d+ maximum order \d+\n", audit):
        raise ArithmeticError(f"Unexpected line-audit output: {audit}")
    return run + audit


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("geometry", type=Path)
    parser.add_argument("line_audit", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if flint_version != "0.9.0":
        raise RuntimeError("This verifier uses python-flint 0.9.0")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    verify_conductors()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        work = [
            pool.submit(python_file, "AllBalanced.py"),
            pool.submit(python_file, "ProjectedSearch.py", 17),
            pool.submit(finite_polygons, args.geometry.resolve()),
        ]
        work.extend(
            pool.submit(classify_range, a, b, args.line_audit.resolve(), args.build.resolve())
            for a, b in RANGES
        )
        for job in work:
            print(job.result(), end="", flush=True)
    print("All odd orders coprime to 15 pass the incidence classification.")


if __name__ == "__main__":
    main()
