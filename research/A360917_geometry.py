"""Verify the explicit lower-bound families using only finite grid graphs.

Usage: python3 A360917_geometry.py
The masks are the same decimal literals checked by Lean in A360917Witness.lean.
Bit zero is the first row. No graph-library dependency is required.
"""
from collections import deque
from json import JSONDecoder
from pathlib import Path


def require(predicate, message):
    if not predicate:
        raise ValueError(message)


def array_after(source, declaration):
    tail = source.split(declaration, 1)[1].lstrip()
    return JSONDecoder().raw_decode(tail)[0]


def predicted(n):
    if n < 7:
        return [0, 13, 20, 28, 36, 43, 51][n]
    return 8 * n + 3 + int(n % 6 in (0, 4, 5))


def induced_graph(word):
    require(all(isinstance(m, int) and 0 <= m < 8192 for m in word),
            "value outside the height-13 mask range")
    vertices = {(x, y) for x, m in enumerate(word) for y in range(13) if m & (1 << y)}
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


def check_path(word):
    graph = induced_graph(word)
    require(len(components(graph)) == 1, "path disconnected")
    require(all(len(neighbors) <= 2 for neighbors in graph.values()), "degree exceeds two")
    require(any(len(neighbors) < 2 for neighbors in graph.values()), "cycle")
    require(len(graph) == predicted(len(word)), "incorrect area")


def boundary(word):
    """Contract each tree but retain all possible attachment sites in the last column."""
    graph = induced_graph(word)
    groups = components(graph)
    owners = {}
    for index, group in enumerate(groups):
        require(all(len(graph[cell]) <= 2 for cell in group), "prefix branches")
        require(any(len(graph[cell]) < 2 for cell in group), "prefix contains a cycle")
        for cell in group:
            owners[cell] = index
    names = {}
    signature = []
    for y in range(13):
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


def main():
    source = Path(__file__).with_name("A360917Witness.lean").read_text()
    short = array_after(source, "def shorts : List (List Nat) :=")
    families = array_after(source, "def pieces : List (List (List Nat)) :=")
    require(len(short) == 32 and len(families) == 6, "missing witnesses")
    for n, word in enumerate(short, 1):
        require(len(word) == n, "short witness length")
        check_path(word)

    for r, (left, block, right) in enumerate(families):
        width = len(left) + len(right)
        require(7 <= width <= 33 and width % 6 == r, "base width")
        require(len(block) == 6 and sum(m.bit_count() for m in block) == 48, "block area")
        require(boundary(left) == boundary(left + block), "boundary mismatch")
        check_path(left + right)
        # Extra direct graph checks provide short concrete examples of the pumping step.
        for k in (1, 2, 5):
            check_path(left + block * k + right)
        print(f"residue {r}, base width {width}, six-column block area 48")
    print("Verified 32 short paths and six repeatable families directly in the grid.")


if __name__ == "__main__":
    main()
