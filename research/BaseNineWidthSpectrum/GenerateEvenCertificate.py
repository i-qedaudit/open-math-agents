#!/usr/bin/env python3
"""Generate or check the Lean case splits for the bounded even-mass census."""
import argparse
from math import comb
from pathlib import Path

GROUPS = (
    ("NineEvenLow", 5, 23), ("NineEvenRangeA", 24, 26),
    ("NineEvenRangeB", 27, 28), ("NineEvenRangeC", 29, 30),
    ("NineEvenRangeD", 31, 31), ("NineEvenRangeE", 32, 32),
    ("NineEvenRangeF", 33, 33),
)


def bands(half_mass, a):
    start = 1
    current = 0
    for b in range(1, half_mass-a-2):
        # For fixed a and b, the final three positive parts sum to half_mass-a-b.
        size = comb(half_mass-a-b-1, 2)
        if current and current+size > 480:
            yield start, b-1
            start = b
            current = 0
        current += size
    yield start, half_mass-a-3


def module_source(name, first, last):
    lines = [
        "import NineEvenCandidates", "",
        "/-! Bounded kernel checks on compositions of the half-mass. -/",
        f"namespace {name}", "open NineEvenCandidates", "",
        "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
    ]
    for n in range(first, last+1):
        for a in range(1, n-3):
            sections = list(bands(n, a))
            lines.append("")
            for low, high in sections:
                lines.append(f"private theorem c{n}_{a}_{low} : band {n} {a} {low} {high-low+1}=true := by decide +kernel")
            lines.extend((
                "", f"private theorem a{n}_{a} {{b : ℕ}} (lo : 1≤b) (hi : b≤{n-a-3}) :",
                f"    (rows {n} {a} b).all (clears 6)=true := by",
            ))
            for low, high in sections[:-1]:
                lines.extend((f"  by_cases cut{high} : b≤{high}",
                              f"  · exact from_band c{n}_{a}_{low} (by omega) (by omega)"))
            low, _ = sections[-1]
            lines.append(f"  exact from_band c{n}_{a}_{low} (by omega) (by omega)")
        lines.extend((
            "", f"private theorem phase{n} {{a b : ℕ}} (ha : 1≤a) (ua : a≤{n-4}) (hb : 1≤b) (ub : b≤{n}-a-3) :",
            f"    (rows {n} a b).all (clears 6)=true := by", "  interval_cases a",
        ))
        lines.extend(f"  · exact a{n}_{a} hb ub" for a in range(1, n-3))
    lines.extend((
        "", f"theorem valid {{N a b : ℕ}} (lo : {first}≤N) (hi : N≤{last}) (ha : 1≤a) (ua : a≤N-4)",
        "    (hb : 1≤b) (ub : b≤N-a-3) : (rows N a b).all (clears 6)=true := by",
        "  interval_cases N",
    ))
    lines.extend(f"  · exact phase{n} ha ua hb ub" for n in range(first, last+1))
    lines.extend(("", f"end {name}", ""))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory for the seven Lean certificates")
    parser.add_argument("--check", action="store_true", help="compare the existing files with the generated text")
    args = parser.parse_args()
    if not args.check:
        args.directory.mkdir(parents=True, exist_ok=True)
    for name, first, last in GROUPS:
        path = args.directory / (name+".lean")
        expected = module_source(name, first, last).encode("utf-8")
        if args.check:
            if path.read_bytes() != expected:
                raise SystemExit(f"Certificate differs from the generated case split in {path}")
        else:
            path.write_bytes(expected)


if __name__ == "__main__":
    main()
