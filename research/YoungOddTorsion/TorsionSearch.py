"""Classify the remaining composite orders using concentrated prime cosets."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, lcm
from pathlib import Path
from struct import Struct

from BalancedMedians import UNITS, ZERO, dot, exceptional_at, hermite, project, scale, sub
from Conductors import covered_order, parameter_records, residual_orders
from FactorLines import eval_zero, field, geometric_zero
from FactorSearch import pad, read_factors
from PrimePowers import annihilator
from ProjectedSearch import Search
from RelativePlane import plane_conditions

# 37 is the first possible least prime above the largest weight considered.
PRIMES = (7, 11, 13, 17, 19, 23, 29, 31, 37)
LINE = Struct("<14i")
PARAMETER = Struct("<4i")


@cache
def occupancy(cutoff, weight):
    """Number of occupied places guaranteed on a prime line through a support point."""
    lower = weight + 1
    for index, prime in enumerate(PRIMES[:-1]):
        if not cutoff <= prime <= weight:
            continue
        following = PRIMES[index + 1]
        if weight < 2 * prime:
            lower = min(lower, prime)
            continue
        for smallest_slice in range(1, weight // prime + 1):
            if following <= 2 * smallest_slice:
                return 1
            different = (weight - prime * smallest_slice) // (following - 2 * smallest_slice)
            lower = min(lower, prime - different)
            if different:
                difference_weight = weight - (prime - 2) * smallest_slice
                lower = min(lower, occupancy(following, difference_weight) - smallest_slice)
    return lower


def global_coords(local, basis):
    return tuple(sum(s * row[j] for s, row in zip(local, basis)) for j in range(6))


def exact_coset_key(basis, offset, den):
    residues = tuple(dot(row, offset) % den for row in annihilator(basis))
    common = gcd(den, *residues)
    return basis, den // common, tuple(c // common for c in residues)


@cache
def complement(dim, basis, prime):
    """Standard coordinate vectors complementary to a saturated row space modulo prime."""
    rows = [[x % prime for x in row[:dim]] for row in basis]
    pivot_columns = []
    for column in range(dim):
        rank = len(pivot_columns)
        pivot = next((k for k in range(rank, len(rows)) if rows[k][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][column], -1, prime)
        unit = [inverse * x % prime for x in rows[rank]]
        for k in range(rank + 1, len(rows)):
            multiple = rows[k][column]
            rows[k] = [(x - multiple * y) % prime for x, y in zip(rows[k], unit)]
        pivot_columns.append(column)
    if len(rows) != len(pivot_columns):
        raise ArithmeticError("Nonsaturated direction lattice in a torsion lift")
    return tuple(j for j in range(dim) if j not in pivot_columns)


def prime_offsets(prime, codim, normalize):
    if not normalize:
        yield from product(range(prime), repeat=codim)
        return
    yield (0,) * codim
    for index in range(codim):
        for tail in product(range(prime), repeat=codim - index - 1):
            yield (0,) * index + (1,) + tail


class IncidenceSearch(Search):
    def __init__(self, cutoff):
        super().__init__(cutoff)
        self.degrees = {}
        self.chart_lines = {}
        self.line_count = 0
        self.finite_points = set()

    @cache
    def quotient_covers(self, dim, phase_den, equations, threshold):
        """Cosets on which at least threshold equations can hold simultaneously."""
        seen = set()
        covers = set()

        def visit(basis, offset, den):
            signature = exact_coset_key(basis, offset, den)
            if signature in seen:
                return
            seen.add(signature)
            total = lcm(den, phase_den)
            lifted = scale(total // den, offset)
            satisfied = 0
            pending = []
            for row, phase in equations:
                direction = project(row, basis)
                constant = (dot(row, lifted) + phase * (total // phase_den)) % total
                if any(direction):
                    pending.append((direction, constant))
                elif constant == 0:
                    satisfied += 1
            if satisfied >= threshold:
                covers.add((basis, offset, den))
                return
            if satisfied + len(pending) < threshold:
                return
            children = set()
            for direction, constant in set(pending):
                children.update(self.cuts(basis, lifted, total, direction, constant))
            for child in sorted(children):
                visit(*child)

        visit(UNITS[:dim], ZERO, 1)
        return tuple(sorted(covers))

    def lifts(self, basis, offset, den, prime, subbasis, fraction, subden):
        total = lcm(den, prime * subden)
        if not subbasis and covered_order(total):
            return
        new_basis = hermite(tuple(global_coords(row, basis) for row in subbasis))
        positions = complement(len(basis), subbasis, prime)
        normalize = gcd(prime, lcm(den, subden)) == 1
        # A prime-to-p offset has a p-th root of the same order. The Galois
        # automorphisms fixing both offsets can then scale the entire p-part.
        if normalize and subden > 1:
            lift = scale(prime * pow(prime, -1, subden), fraction)
        else:
            lift = fraction
        for values in prime_offsets(prime, len(positions), normalize):
            parameter = list(lift[: len(basis)])
            for index, value in zip(positions, values):
                parameter[index] += subden * value
            motion = global_coords(parameter, basis)
            new_offset = tuple(
                (x * (total // den) + y * (total // (prime * subden))) % total
                for x, y in zip(offset, motion)
            )
            common = gcd(total, *new_offset)
            yield new_basis, tuple(x // common for x in new_offset), total // common

    def visit(self, basis, offset, den):
        if basis:
            super().visit(basis, offset, den)
            return
        raw = global_coords(offset, self.original)
        common = gcd(den, *raw)
        n = den // common
        if covered_order(n) or gcd(raw[5] // common, n) != 1:
            return
        inverse = pow(raw[5] // common, -1, n)
        point = tuple(x // common * inverse % n for x in raw)
        key = n, point
        if key in self.finite_points or not exceptional_at(point, n):
            return
        self.finite_points.add(key)
        if geometric_zero(point, n):
            raise ArithmeticError(("Unexpected projective concurrence", n, point))

    def unresolved(self, basis, offset, den, coefficients, odd):
        if len(basis) == 2:
            conditions = plane_conditions(den, self.cutoff, tuple(sorted(coefficients.items())))
            if conditions is not None:
                children = set()
                for direction, n in conditions:
                    children.update(self.cuts(basis, offset, den, scale(n, direction), 0))
                for child in sorted(children):
                    self.visit(*child)
                return
        if len(odd) > 36:
            return super().unresolved(basis, offset, den, coefficients, odd)
        threshold = occupancy(self.cutoff, len(odd))
        multiplicity = Counter(row for row, _ in odd)
        seed, phase = min(odd, key=lambda item: multiplicity[item[0]])
        if multiplicity[seed] >= threshold:
            return super().unresolved(basis, offset, den, coefficients, odd)

        # The seed either collides exactly or is supported on a populated prime line.
        children = set()
        for row, h in odd:
            if row != seed:
                children.update(self.cuts(basis, offset, den, sub(row, seed), h - phase))
        for child in sorted(children):
            self.visit(*child)
        for prime in PRIMES:
            if not self.cutoff <= prime <= len(odd):
                continue
            equations = tuple(
                sorted((pad(sub(row, seed)), prime * (h - phase) % den) for row, h in odd)
            )
            for subbasis, fraction, subden in self.quotient_covers(
                len(basis), den, equations, threshold
            ):
                if len(subbasis) == len(basis):
                    raise ArithmeticError("A prime cluster did not cut the dimension")
                for child in self.lifts(basis, offset, den, prime, subbasis, fraction, subden):
                    self.visit(*child)

    def line(self, basis, offset, den, coefficients, span):
        if den > 1:
            prime, powers = field(den)
            by_slope = Counter()
            for (slope, phase), value in coefficients.items():
                by_slope[slope] += value * powers[phase]
            if not any(v % prime for v in by_slope.values()):
                exact = {}
                for (slope, phase), value in coefficients.items():
                    exact.setdefault(slope, Counter())[phase] += value
                if all(eval_zero(row, den) for row in exact.values()):
                    raise ArithmeticError("An exceptional line has identically zero factor")
        self.line_count += 1
        direction = global_coords(basis[0], self.original)
        if not residual_orders(den, span, abs(direction[5]), self.cutoff):
            return
        translated = tuple(x % den for x in global_coords(offset, self.original))
        key = (den,) + translated + direction
        self.chart_lines[key] = max(span, self.chart_lines.get(key, 0))
        self.degrees[den] = max(span, self.degrees.get(den, 0))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cutoff", type=int, choices=(7, 11, 13, 17))
    parser.add_argument("start", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    if not 0 <= args.start < args.stop <= 30:
        parser.error("The selected range must lie within the 30 matching charts")
    args.output_dir.mkdir(parents=True, exist_ok=True)
    search = IncidenceSearch(args.cutoff)
    with (args.output_dir / "lines.bin").open("wb") as lines:
        for index, (basis, factors) in enumerate(read_factors()):
            if not args.start <= index < args.stop:
                continue
            search.chart_lines.clear()
            search.analyze(basis, factors)
            if search.stuck:
                raise ArithmeticError(("Unresolved positive-dimensional chart", search.stuck))
            for key, span in sorted(search.chart_lines.items()):
                lines.write(LINE.pack(key[0], span, *key[1:]))
            print(f"Chart {index}: {len(search.chart_lines)} residual lines", flush=True)
    with (args.output_dir / "parameters.bin").open("wb") as output:
        for den, span in sorted(search.degrees.items()):
            for record in sorted(parameter_records(den, span, args.cutoff)):
                output.write(PARAMETER.pack(*record))
    print(
        f"Verified {search.line_count} nonzero line polynomials and "
        f"{len(search.finite_points)} residual isolated tuples.",
        flush=True,
    )


if __name__ == "__main__":
    main()
