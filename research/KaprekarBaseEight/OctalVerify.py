"""Independently verify a width-induction certificate using exact integer linear arithmetic."""

from OctalAffine import *
from pathlib import Path
from functools import lru_cache
from time import monotonic
import json, gzip, sys
import ppl
import z3

LOCAL = Path(__file__).resolve().parent
INC = ppl.Poly_Con_Relation.is_included()
DIS = ppl.Poly_Con_Relation.is_disjoint()
V = tuple(ppl.Variable(i) for i in range(6))


@lru_cache(maxsize=50000)
def con(f):
    return ppl.Linear_Expression(f[1:], f[0]) >= 0


def new(rows=()):
    p = ppl.C_Polyhedron(6, "universe")
    for f in rows:
        p.add_constraint(con(f))
    return p


def cut(p, f):
    f = norm(f)
    if not any(f[1:]):
        return p if f[0] >= 0 else None
    rel = p.relation_with(con(f))
    if rel.implies(INC):
        return p
    if rel.implies(DIS):
        return None
    q = ppl.C_Polyhedron(p)
    q.add_constraint(con(f))
    return q


def restrict(p, rows):
    for f in rows:
        if p is None:
            break
        p = cut(p, f)
    return p


ZV = z3.Ints("w q x y u z")


@lru_cache(maxsize=50000)
def linear(row, eq):
    value = sum((c * v for c, v in zip(row[1:], ZV) if c), row[0])
    return value == 0 if eq else value >= 0


def pt(p):
    if p is None or p.is_empty():
        return None
    for g in p.minimized_generators():
        if g.is_point() and int(g.divisor()) == 1:
            return tuple(int(g.coefficient(i)) for i in V)
    solver = z3.SolverFor("QF_LIA")
    for f in p.minimized_constraints():
        row = (int(f.inhomogeneous_term()), *(int(f.coefficient(i)) for i in V))
        solver.add(linear(row, f.is_equality()))
    ans = solver.check()
    assert ans in (z3.sat, z3.unsat)
    if ans == z3.unsat:
        return None
    m = solver.model()
    return tuple(m.eval(v, model_completion=True).as_long() for v in ZV)


def implies(p, f):
    negp = cut(p, flip(f))
    return negp is None or pt(negp) is None


def guards(p, rows):
    for f in rows:
        if not implies(p, f):
            raise AssertionError((f, pt(cut(p, flip(f)))))


def cover(p, groups, out=VARS):
    """At each integer witness remove a verified, covering convex piece."""
    point = pt(p)
    if point is None:
        return
    target = (point[0], *(val(f, point) for f in out))
    options = [g for g in groups if true_at(g, target)]
    if not options:
        raise AssertionError(("uncovered", point, target, p.minimized_constraints()))

    def remaining(g):
        return [r for f in g if cut(p, flip(r := norm(subst(f, out)))) is not None]

    choices = []
    for g in options:
        rem = remaining(g)
        if not rem:
            return
        choices.append((len(rem), rem))
    _, fs = min(choices)
    for f in fs:
        no = cut(p, flip(f))
        if no is not None:
            cover(no, groups, out)
        p = cut(p, f)
        assert p is not None


def all_outputs(p, node, yes, no):
    tag = node[0]
    if tag == "if":
        _, a, l, r = node
        left = cut(p, a)
        right = cut(p, flip(a))
        if left is not None:
            all_outputs(left, l(), yes, no)
        if right is not None:
            all_outputs(right, r(), yes, no)
    elif tag == "none":
        no(p)
    else:
        yes(p, node[1], node[2])


def dead(p):
    assert pt(p) is None, pt(p)


def nothing(p):
    pass


def get_data():
    body = json.loads(gzip.decompress((LOCAL / "OctalRegions.json.gz").read_bytes()))
    assert len(body) == 19 and all(len(l) == len(OFFSETS) for l in body)
    return [
        {d: [standardize(group) for group in col] for d, col in zip(OFFSETS, row)}
        for row in body
    ]


def job(task):
    k, i = task
    d = OFFSETS[i]
    t = monotonic()
    layers = get_data()
    cat = catalogue()
    listed = {f: [v[0] for v in a] for f, a in cat.items()}
    dom = hist(d, VARS)
    if k == -2:  # Closure and the actual transitions of every catalogue family.
        for group, e, want in cat[d]:
            p = new((*dom, *group))

            def check(s, target, out):
                if target != e:
                    dead(s)
                    return
                guards(s, [f for a, b in zip(out, want) for f in eq(a, b)])
                cover(s, listed[e], out)

            all_outputs(p, branch(d), check, dead)
    elif k == -1:  # All minimum states that avoid the catalogue enter layer zero.
        cover(new((*dom, *eq(W, Z))), layers[0][d] + listed[d])
    else:
        for group in layers[k][d]:
            p = new(group)
            if p.is_empty():
                continue

            def propagate(s, e, out):
                # An orbit with at least two zeros must keep the same zero count.
                q2 = out[0]
                eligible = restrict(s, [sub(out[4], W)])
                if eligible is None:
                    return
                dest = layers[k + 1 if k < 18 else 15][e] + listed[e]
                small = cut(eligible, shift(neg(Q), 1))
                if small is not None:
                    cover(small, dest, out)
                large = restrict(eligible, [shift(Q, -2), *eq(Q, q2)])
                if large is not None:
                    cover(large, dest, out)

            all_outputs(p, branch(d), propagate, nothing)
            if k >= 15:
                guards(p, hist(d, DOWN))
                for listed_group in listed[d]:
                    dead(restrict(p, [subst(f, DOWN) for f in listed_group]))

                def commute(s, e, out):
                    def smaller(r, j, downout):
                        if e != j:
                            dead(r)
                            return
                        guards(
                            r,
                            [
                                f
                                for a, b in zip(downout, [subst(a, out) for a in DOWN])
                                for f in eq(a, b)
                            ],
                        )

                    for g in ((shift(neg(Q), 1),), (shift(Q, -2), *eq(Q, out[0]))):
                        r = restrict(s, g)
                        if r is not None:
                            all_outputs(r, branch(d, DOWN), smaller, dead)

                all_outputs(p, branch(d), commute, nothing)
    print(k, i, "checked", round(monotonic() - t, 2), flush=True)
    return True


def bounds(i):
    d = OFFSETS[i]
    p = new(hist(d, VARS))

    def check(s, e, h):
        guards(s, hist(e, h))
        small = cut(s, shift(neg(Q), 1))
        if small is not None:
            guards(small, [sub(ONE, h[0])])
        high = cut(s, shift(Q, -2))
        if high is not None:
            guards(high, [sub(Q, h[0])])

    all_outputs(p, branch(d), check, nothing)
    print("zero bound", i, flush=True)


def distinct():
    # The two zero-free fixed point families share the uniform case. Put that case
    # in the first family for the disjoint count used in the generating functions.
    table = catalogue()
    for i, d in enumerate(OFFSETS):
        groups = [g for g, _, _ in table[d]]
        if d == (0, 0, 0):
            groups[3] = (*groups[3], shift(sub(Z, X), -1))
        for j, g in enumerate(groups):
            p = new(g)
            guards(p, hist(d, VARS))
            for b in groups[:j]:
                dead(restrict(p, b))
    print(
        "The catalogue has disjoint phases after the uniform fixed points are counted once."
    )


def main():
    import argparse
    from concurrent.futures import ProcessPoolExecutor

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jobs", type=int, default=6, help="number of worker processes"
    )
    args = parser.parse_args()
    distinct()
    tasks = [(k, i) for k in range(-2, 19) for i in range(len(OFFSETS))]
    with ProcessPoolExecutor(max_workers=args.jobs) as workers:
        list(workers.map(bounds, range(len(OFFSETS))))
        assert all(workers.map(job, tasks))
    print(
        "Verified all 273 catalogue, entry and transfer cases and all thirteen zero-count bounds."
    )


if __name__ == "__main__":
    main()
