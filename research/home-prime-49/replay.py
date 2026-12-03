"""Expand exact elliptic trace witnesses and verify the 49 trajectory in Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parent
MODULES = [f"HomePrimeOrbit{i:03}" for i in [*range(8, 113, 8), 118]]
BASE = ["HomePrimeCertCore", "HomePrimeCertSegments", "HomePrimeTerminal"]
FINAL = "HomePrime49Limit"


def point_literal(point):
    if point is None:
        return "(.infinity)"
    x, y = point
    return f"(.affine {x} {y})"


def add_points(left, right, modulus, coefficient):
    if left is None:
        return right, None
    if right is None:
        return left, None
    x1, y1 = left
    x2, y2 = right
    if x1 == x2:
        if (y1 + y2) % modulus == 0:
            return None, None
        if y1 != y2:
            raise ValueError("Invalid tangent in elliptic certificate")
        numerator, denominator = 3 * x1 * x1 + coefficient, 2 * y1
    else:
        numerator, denominator = y2 - y1, x2 - x1
    inverse = pow(denominator, -1, modulus)
    slope = numerator * inverse % modulus
    x = (slope * slope - x1 - x2) % modulus
    y = (slope * (x1 - x) - y1) % modulus
    return (x, y), inverse


def elliptic_proof(witness):
    modulus, a, x, y, order = witness
    b = (y*y - x*x*x - a*x) % modulus
    inverse = pow(4*a**3 + 27*b*b, -1, modulus)
    start = (x, y)
    curve = f"{modulus} {a} {b}"
    lines = [
        f"theorem pr{modulus} : Nat.Prime {modulus} := by",
        f"  have h0 := HomePrimeCert.origin {curve} {point_literal(start)}",
    ]
    bits = f"{order:b}"
    result = None
    prefix = 0
    for index, offset in enumerate(range(0, len(bits), 8), 1):
        block = bits[offset:offset+8]
        inverses = []
        for bit in block:
            result, w = add_points(result, result, modulus, a)
            if w is not None:
                inverses.append(w)
            if bit == "1":
                result, w = add_points(result, start, modulus, a)
                if w is not None:
                    inverses.append(w)
        value = int(block, 2)
        prefix = (prefix << len(block)) + value
        lines.extend([
            f"  have h{index} : HomePrimeCert.Represents {curve} {prefix} "
            f"{point_literal(start)} {point_literal(result)} :=",
            f"    HomePrimeCert.block (s := {value}) (k := {len(block)}) "
            f"(ws := {inverses}) h{index-1} (by decide) (by decide +kernel) (by decide)",
        ])
    if result is not None or prefix != order:
        raise ValueError(f"Invalid elliptic order witness for {modulus}")
    lines.append(f"  exact HomePrimeCert.certify (u := {inverse}) pr{order} (by decide +kernel) h{index}")
    return "\n".join(lines)


def expand(build):
    hashes = json.loads((SOURCE / "sha256.json").read_text())
    for name in BASE + [FINAL]:
        shutil.copyfile(SOURCE / (name + ".lean"), build / (name + ".lean"))
    for name in MODULES:
        template = SOURCE / "templates" / (name + ".lean.in")
        parts = []
        for line in template.read_text().splitlines():
            if line.startswith("-- ECPP "):
                line = elliptic_proof(json.loads(line.removeprefix("-- ECPP ")))
            parts.append(line)
        data = ("\n".join(parts) + "\n").encode()
        if hashlib.sha256(data).hexdigest() != hashes[name]:
            raise ValueError(f"Source hash differs for {name}")
        (build / (name + ".lean")).write_bytes(data)


def verify(checkout, build):
    subprocess.run(["lake", "build", "FormalConjectures.OEIS.«37274»"], cwd=checkout, check=True)
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=checkout, text=True).strip()
    for name in BASE + MODULES + [FINAL]:
        print(f"Checking {name}", flush=True)
        subprocess.run(
            ["lake", "env", "env", "LEAN_PATH=" + str(build) + os.pathsep + lean_path,
             "lean", "-j", "2", "--root=" + str(build), "-o", str(build / (name + ".olean")),
             str(build / (name + ".lean"))],
            cwd=checkout, check=True,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal-conjectures", type=Path, default=Path(".oma/formal-conjectures"))
    parser.add_argument("--output", type=Path, help="keep expanded sources and build products here")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        build = (options.output or Path(temp)).resolve()
        build.mkdir(parents=True, exist_ok=True)
        expand(build)
        verify(options.formal_conjectures.resolve(), build)


if __name__ == "__main__":
    main()
