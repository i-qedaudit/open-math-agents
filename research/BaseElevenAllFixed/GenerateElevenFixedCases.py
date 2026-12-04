"""Generate finite Lean certificates for the base-eleven fixed-point classification."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAX_DIGIT = 10
EDGES = [(l, h) for l in range(11) for h in range(l + 1, 11)]
INDEX = {e: i for i, e in enumerate(EDGES)}
GROUPS = {"A": [0], "B": [1], "C": [2, 3], "D": list(range(4, 10))}


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def mask_of(entries):
    return sum(1 << j for j in entries)


def contains(outer, inner):
    return outer[0] <= inner[0] and inner[1] <= outer[1]


def gap(e):
    return e[1] - e[0]


def slope(f, e):
    return f[e[0]] + f[e[1]] - f[gap(e)] - f[MAX_DIGIT - gap(e)]


def end_correction(f, outer, inner):
    a, b = gap(outer), gap(inner)
    return f[b-1] - f[b] + f[11-a] - f[10-a]


class Certificates:
    def __init__(self, source):
        self.weights = source["weights"]
        self.scores = [[slope(f, e) for e in EDGES] for f in self.weights]
        self.positive = [mask_of(j for j, x in enumerate(v) if x > 0) for v in self.scores]
        self.negative = [mask_of(j for j, x in enumerate(v) if x < 0) for v in self.scores]
        self.comparable = [
            mask_of(j for j, e in enumerate(EDGES) if contains(p, e) or contains(e, p))
            for p in EDGES
        ]
        self.catalog = {
            (mask_of(INDEX[tuple(e)] for e in path), c): j
            for j, (path, c) in enumerate(source["survivors"])
        }
        self.counts = dict(boxes=0, close=0, thin=0, fork=0, hit=0)

    def box(self, outer, inner, c):
        self.counts["boxes"] += 1
        req = (1 << INDEX[outer]) | (1 << INDEX[inner])
        allow = mask_of(j for j, e in enumerate(EDGES) if contains(outer, e) and contains(e, inner))
        mids = [0 if c is None else f[c] - f[10] for f in self.weights]
        limit = [end_correction(f, outer, inner) - m for f, m in zip(self.weights, mids)]
        return self.visit(c, mids, limit, req, allow)

    def visit(self, c, mids, limit, req, allow):
        lower = [sum(v[j] for j in indices(req)) for v in self.scores]
        shrinks = []
        action = None
        while action is None:
            earlier = allow
            for i, forbid in enumerate(self.negative):
                if allow & forbid or mids[i] < 0:
                    continue
                if lower[i] > limit[i]:
                    self.counts["close"] += 1
                    action = f".close {i}"
                    break
                if lower[i] == limit[i]:
                    ruled_out = (allow & ~req) & self.positive[i]
                    if ruled_out:
                        shrinks.append(i)
                        allow &= ~ruled_out
            if earlier == allow:
                break
        if action is None:
            extra = allow & ~req
            if not extra:
                self.counts["hit"] += 1
                action = f".hit {self.catalog[req, c]}"
            else:
                self.counts["fork"] += 1
                j = max(indices(extra), key=lambda p: ((allow & ~self.comparable[p]).bit_count(), -p))
                no = self.visit(c, mids, limit, req, allow ^ (1 << j))
                yes = self.visit(c, mids, limit, req | (1 << j), allow & self.comparable[j])
                l, h = EDGES[j]
                action = f".fork ({l},{h}) ({no}) ({yes})"
        for i in reversed(shrinks):
            self.counts["thin"] += 1
            action = f".thin {i} ({action})"
        return action

    def group(self, name, lows):
        lines = [
            "import ElevenSpecialBoxes", "",
            "/-! Generated interval certificates. Each root is checked by the Lean kernel. -/",
            f"namespace ElevenSpecialCases{name}", "open KaprekarBoxCertificate ElevenSpecialBoxes",
            "", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
        ]
        for l in lows:
            for h in range(l+1, 11):
                traces = [
                    self.box((l,h), inner, c) for inner in EDGES if contains((l,h), inner)
                    for c in (None, *range(inner[0], inner[1]+1))
                ]
                lines.append(f"private def table{l}_{h} : List Trace := [")
                for start in range(0, len(traces), 6):
                    group = ",".join(traces[start:start+6])
                    lines.append("  " + group + ("," if start + 6 < len(traces) else "]"))
                lines += [f"private theorem verified{l}_{h} : bundle (keys ({l},{h})) table{l}_{h}=true :=",
                          "  by decide +kernel", ""]
            lines += [f"theorem row{l} (h : ℤ) (lo : {l} < h) (hi : h ≤ 10) :",
                      f"    ∃ ts, bundle (keys ({l},h)) ts=true := by", "  interval_cases h"]
            lines += [f"  · exact ⟨_,verified{l}_{h}⟩" for h in range(l+1,11)]
            lines.append("")
        return "\n".join(lines+[f"end ElevenSpecialCases{name}", ""])


def weight_source(source):
    rows = ["[" + ",".join(map(str, row)) + "]" for row in source["weights"]]
    shapes = []
    for path, c in source["survivors"]:
        edges = "[" + ",".join(f"({l},{h})" for l,h in path) + "]"
        center = "none" if c is None else f"some {c}"
        shapes.append(f"({edges}, {center})")
    return ("import KaprekarBoxCertificate\n\n"
            "/-! Digit weights and nested shapes for the base-eleven fixed-point certificate. -/\n"
            "namespace ElevenFixedWeights\n"
            "open NestedKaprekarBands NestedKaprekarGeometry KaprekarBoxCertificate\n\n"
            "def rows : Weights := [\n  " + ",\n  ".join(rows) + "]\n\n"
            "def catalog : List Shape := [\n  " + ",\n  ".join(shapes) + "]\n\n"
            "theorem catalog_ordered (s) (mem : s ∈ catalog) : s.1.Pairwise strict := by\n"
            "  have tested : catalog.all (fun row => decide (row.1.Pairwise strict))=true := by decide +kernel\n"
            "  exact of_decide_eq_true (List.all_eq_true.mp tested s mem)\n\nend ElevenFixedWeights\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("directory", nargs="?", type=Path, default=HERE)
    args = parser.parse_args()
    source = json.loads((args.directory / "ElevenFixedCertificate.json").read_text())
    generator = Certificates(source)
    outputs = {"ElevenFixedWeights.lean": weight_source(source)}
    for component, lows in GROUPS.items():
        outputs[f"ElevenSpecialCases{component}.lean"] = generator.group(component, lows)
    for name, result in outputs.items():
        path = args.directory / name
        if args.check:
            if result != path.read_text():
                raise SystemExit(f"Certificate differs in {path.name}")
        else:
            path.write_text(result)
    assert generator.counts["boxes"] == 3432 and generator.counts["hit"] == 7
    if not args.check:
        print(generator.counts)


if __name__ == "__main__":
    main()
