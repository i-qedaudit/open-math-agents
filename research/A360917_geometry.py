"""Verify the explicit lower-bound families using only finite grid graphs.

Usage: python3 A360917_geometry.py [13|14|15]
The masks are the same decimal literals checked in the two companion Lean witness modules.
Bit zero is the first row. No graph-library dependency is required.
"""
from collections import deque
from json import JSONDecoder
from pathlib import Path
import sys


def require(predicate, message):
    if not predicate:
        raise ValueError(message)


def array_after(source, declaration):
    tail = source.split(declaration, 1)[1].lstrip()
    return JSONDecoder().raw_decode(tail)[0]


def predicted(height, n):
    if height == 14:
        initial = [0,14,21,30,38,46,55,64,72,82,89,98,107,115,123,134,142,150]
        return initial[n] if n < 18 else 52 * (n // 6) + [3,12,20,30,38,47][n % 6]
    if height == 15:
        initial = [0,15,23,32,41,49,59,68,77,87,96,105,115,123,134,142,152,162,171,179,190,199,208,218,227,235]
        return initial[n] if n < 26 else 28 * (n // 3) + [3,12,22][n % 3]
    if n < 7:
        return [0, 13, 20, 28, 36, 43, 51][n]
    return 8 * n + 3 + int(n % 6 in (0, 4, 5))


def induced_graph(height, word):
    require(all(isinstance(m, int) and 0 <= m < (1 << height) for m in word),
            "value outside the allowed column mask range")
    vertices = {(x, y) for x, m in enumerate(word) for y in range(height) if m & (1 << y)}
    return {v: {w for w in ((v[0] - 1, v[1]), (v[0] + 1, v[1]),
                             (v[0], v[1] - 1), (v[0], v[1] + 1)) if w in vertices}
            for v in vertices}


def components(graph):
    unseen = set(graph)
    result = []
    while unseen:
        seed = unseen.pop()
        queue = deque([seed])
        component = {seed}
        while queue:
            for neighbor in graph[queue.popleft()] & unseen:
                unseen.remove(neighbor)
                component.add(neighbor)
                queue.append(neighbor)
        result.append(component)
    return result


def check_path(height, word):
    graph = induced_graph(height, word)
    require(len(components(graph)) == 1, "path disconnected")
    require(all(len(neighbors) <= 2 for neighbors in graph.values()), "degree exceeds two")
    require(any(len(neighbors) < 2 for neighbors in graph.values()), "cycle")
    require(len(graph) == predicted(height, len(word)), "incorrect area")


def boundary(height, word):
    """Contract each tree but retain all possible attachment sites in the last column."""
    graph = induced_graph(height, word)
    groups = components(graph)
    owners = {}
    for index, group in enumerate(groups):
        require(all(len(graph[cell]) <= 2 for cell in group), "prefix branches")
        require(any(len(graph[cell]) < 2 for cell in group), "prefix contains a cycle")
        for cell in group:
            owners[cell] = index
    names = {}
    signature = []
    for y in range(height):
        v = (len(word) - 1, y)
        if v not in graph:
            signature.append(None)
        elif len(graph[v]) == 2:
            signature.append("saturated")
        else:
            label = names.setdefault(owners[v], len(names))
            signature.append((label, len(graph[v])))
    require(len(names) == len(groups), "component has no live attachment site")
    return signature


def main(height):
    if height == 13:
        filename, suffix, onset, cut, gain = "A360917Witness.lean", "", 7, 33, 48
    elif height == 14:
        filename, suffix, onset, cut, gain = "A360917ExplicitStrips.lean", "14", 18, 26, 52
    elif height == 15:
        filename, suffix, onset, cut, gain = "A360917ExplicitStrips.lean", "15", 26, 37, 56
    else:
        raise ValueError("supported heights are 13, 14 and 15")
    source = Path(__file__).with_name(filename).read_text()
    short = array_after(source, f"def shorts{suffix} : List (List Nat) :=")
    families = array_after(source, f"def pieces{suffix} : List (List (List Nat)) :=")
    require(len(short) == cut - 1 and len(families) == 6, "missing witnesses")
    for n, word in enumerate(short, 1):
        require(len(word) == n, "short witness length")
        check_path(height, word)

    for r, (left, block, right) in enumerate(families):
        width = len(left) + len(right)
        require(onset <= width <= cut and width % 6 == r, "base width")
        require(len(block) == 6 and sum(m.bit_count() for m in block) == gain, "block area")
        require(boundary(height, left) == boundary(height, left + block), "boundary mismatch")
        check_path(height, left + right)
        for k in (1, 2, 5):
            check_path(height, left + block * k + right)
        print(f"residue {r}, base width {width}, six-column block area {gain}")
    print(f"Verified {len(short)} short paths and six repeatable families directly in the grid.")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 A360917_geometry.py [13|14|15]")
    main(int(sys.argv[1]) if len(sys.argv) == 2 else 13)
