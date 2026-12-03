"""Verify the complete decimal catalogue and optionally compare the six OEIS width tables."""

from itertools import accumulate
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import argparse
from FoldedWindows import F, initial, PERIODS, ENDPOINTS

VARS = ("x", "y", "u", "v", "z")


def aset(expression):
    return F.isl.Set.read_from_str(
        F.isl.DEFAULT_CONTEXT, "{[x,y,u,v,z]:" + expression + "}"
    )


def form(e):
    return (
        "("
        + "+".join(
            [str(e[0])] + [str(i) + "*" + s for i, s in zip(e[1:], VARS) if i]
        ).replace("+-", "-")
        + ")"
    )


def image(domain, values):
    mapping = F.isl.Map.read_from_str(
        F.isl.DEFAULT_CONTEXT, "{[x,y,u,v,z]->[" + ",".join(map(form, values)) + "]}"
    )
    return domain.apply(mapping)


def add(table, key, region):
    table[key] = table[key].union(region) if key in table else region


# Each formula gives possible paired counts at a representative phase in the paper's tables.
FAMILIES = {
    (1, 1, 9): "y=x and v=x and 0<=z<=u and z<x",
    (1, 2, 6): "x=0 and y=1 and u>=1 and v=0 and z=0",
    (
        1,
        2,
        8,
    ): "x>=1 and ((y=x and u>=x and v=x and z=x) or (y>=x+3 and 3u=2x+y and 3v=x+2y and z=v))",
    (1, 5, 5): "x=0 and y=0 and u=0 and v=z and v>=1",
    (2, 1, 8): "x=2 and y=2 and u>=2 and v=0 and z=1",
    (2, 2, 8): "x>=1 and x<=u<=y and 2v=y+u and z=v and 3u!=2x+y",
    (2, 4, 5): "x=0 and y=0 and u=0 and v=2 and z=1",
    (3, 1, 6): "x>=1 and y=0 and u>=2 and v>=1 and z=0",
    (3, 1, 9): "0<=z<=u and z<x and z<y and z<v and (x!=y or x!=v)",
    (4, 2, 6): "x=0 and y=1 and u=1 and v=0 and z=1",
    (4, 2, 7): "x=0 and y=2 and u=0 and v=0 and z=1",
    (5, 1, 1): "x=1 and y=0 and u=0 and v=0 and z=0",
    (
        5,
        1,
        8,
    ): "(x>=3 and x-y<=v<x and x-2<=z<=u and y-1<=z<=y and z<=v) or (x>=2 and 1<=y<=4-x and u>=1 and v=1 and z=1) or (x>=2 and x-1<=y<=x and u>=x-1 and v=x and z=x-1)",
    (7, 1, 4): "x=1 and y=1 and u>=0 and v=1 and z=0",
    (8, 1, 7): "x=1 and ((y=1 and u=0 and v=1) or (y=2 and u=2 and v=0)) and z=1",
    (14, 1, 7): "x=1 and 1<=y<=2 and u=1 and v=2-y and z=1",
}


def classify(task):
    period, low, high, constant = task
    domain, start = initial(low, high)
    center = start[2][-1]
    width = F.plus(F.summ(start[2][:5]), F.summ(start[2]))
    if not constant and low == 5:
        domain = F.clip(domain, center, True)
    representatives = aset("1=0")
    phases = {}
    liftable = {}

    def visit(cell, state, history, depth):
        nonlocal representatives
        if depth == period:
            fixed = F.eqstate(cell, start, state)
            if fixed is None:
                return
            exact = fixed.to_set()
            for j in range(1, period):
                if period % j == 0:
                    shorter = F.eqstate(fixed, start, history[j])
                    if shorter is not None:
                        exact = exact.subtract(shorter)
            if exact.is_empty():
                return
            representatives = representatives.union(exact)
            can_lift = all(t[:2] == (1, 9) for t in history)
            for lo, hi, coords in history[:-1]:
                s = image(exact, coords[1:])
                add(phases, (lo, hi), s)
                if can_lift:
                    add(liftable, (lo, hi), s)
            return
        if depth and period % depth == 0:
            eq = F.eqstate(cell, start, state)
            if eq is not None and cell.is_subset(eq):
                return
        digits = F.new_hist(state)
        cuts = tuple(accumulate(digits[:-1], F.plus))
        for part, ordered in F.sorted_cuts(cell, cuts, width):
            z = F.minus(width, F.plus(ordered[-1], ordered[-1]))
            delta = F.minus(z, center)
            if constant or depth + 1 == period:
                part = F.clip(part, delta, True)
            elif depth == 0:
                part = F.clip(part, F.addc(delta, -2), True)
            else:
                part = F.clip(part, delta)
            if part is None:
                continue
            m = tuple(
                reversed([F.minus(x, y) for x, y in zip(ordered, (F.zero,) + ordered)])
            )
            vals = (m[8], *(F.plus(m[i - 1], m[8 - i]) for i in range(1, 5)), z)
            for q, b, a in F.nonzero_extremes(part, m):
                if constant and (b, a) < (low, high):
                    continue
                if depth + 1 == period and (b, a) != (low, high):
                    continue
                q = F.clip(q, F.addc(vals[0], -int(a == 9)), True)
                if q is not None:
                    next_state = (b, a, vals)
                    visit(q, next_state, history + [next_state], depth + 1)

    if domain is not None:
        visit(domain, start, [start], 0)
    ident = (period, low, high)
    listed_constant = ident != (2, 4, 5)
    condition = FAMILIES.get(ident, "1=0") if constant == listed_constant else "1=0"
    expected = aset(condition)
    if not representatives.is_equal(expected):
        raise ArithmeticError(
            ("catalogue mismatch", task, str(representatives.coalesce()))
        )

    def serialize(table):
        return [(t, str(s.coalesce())) for t, s in table.items()]

    return period, serialize(phases), serialize(liftable)


def crosscheck(results, directory):
    all_phases = {}
    all_lifts = {}
    for p, phases, lift in results:
        for table, items in ((all_phases, phases), (all_lifts, lift)):
            for t, raw in items:
                add(table, (p, *t), F.isl.Set.read_from_str(F.isl.DEFAULT_CONTEXT, raw))

    seqs = {164733: 1, 164734: 2, 164735: 3, 164736: 5}
    rows_by_seq = {}
    widths = {p: 0 for p in PERIODS}
    for seq in range(164731, 164737):
        f = directory / f"b{seq}.txt"
        rows = [
            tuple(map(int, s.split()))
            for s in f.read_text().splitlines()
            if s.strip() and not s.startswith("#")
        ]
        if not rows or [n for n, _ in rows] != list(range(1, len(rows) + 1)):
            raise ValueError(
                ("expected a consecutive b-file starting at width one", seq)
            )
        rows_by_seq[seq] = rows
        for p in PERIODS if seq not in seqs else (seqs[seq],):
            widths[p] = max(widths[p], len(rows))

    def counts(table):
        result = {p: [0] * (widths[p] + 1) for p in PERIODS}
        for (p, b, a), s in table.items():
            q = int(a == 9)
            s = s.coalesce()
            for n in range(1, widths[p] + 1):
                w = aset(f"2*(x+y+u+v+{q})+z={n}")
                result[p][n] += s.intersect(w).count_val().to_python()
        return result

    base = counts(all_phases)
    lift = counts(all_lifts)
    cycles = {}
    for p in PERIODS:
        for n in range(1, widths[p] + 1):
            points = base[p][n] + sum(lift[p][w] for w in range(n - 2, 0, -2))
            if n == 2 and p == 5:
                points -= 5
            if n == 1 and p == 1:
                points += 1
            assert points % p == 0
            cycles[n, p] = points // p
    count = 0
    for seq, rows in rows_by_seq.items():
        for n, v in rows:
            if seq in seqs:
                theory = cycles[n, seqs[seq]]
            else:
                theory = sum(
                    (p if seq == 164732 else 1) * cycles[n, p] for p in PERIODS
                )
            if theory != v:
                raise ArithmeticError((seq, n, theory, v))
            count += 1
    print("All", count, "tabulated OEIS width counts agree.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--oeis-dir", type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    tasks = [
        (p, b, a, constant)
        for p in PERIODS
        for b, a in ENDPOINTS
        for constant in (True, False)
        if constant or (p > 1 and (b < 5 == a or b == 5 < a))
    ]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(classify, tasks))
    print(
        "Verified every catalogue entry across",
        len(tasks),
        "period and endpoint cases.",
    )
    if args.oeis_dir:
        crosscheck(results, args.oeis_dir)


if __name__ == "__main__":
    main()
