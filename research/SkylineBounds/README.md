# Self-consistent visibility skylines

For a skyline of length $n$, let $a(n)$ be the least total height when each roof sees exactly as many roofs as its own height. Intermediate roofs on a line of sight count as visible. Dmytro Inosov conjectured that $a(n+1)\ge a(n)+2$ for $n\ge1$. [OEIS A401614](https://oeis.org/A401614)

**Every length admits a valid skyline of cost at most $8192n^{\sqrt5-1}$.** The same construction bounds its highest roof by $64n^{(\sqrt5-1)/2}$. It joins shorter valid skylines with tall roofs of two prescribed heights. In the version with constant blocks the leading upper bound is $(3/2^{2/3}+o(1))n^{4/3}$. The consecutive-length conjecture remains open. [Three-page proof](SkylineBounds.pdf) · [LaTeX source](SkylineBounds.tex)

The Lean development proves a restriction on any valid skyline. If $T_k$ roofs have height at least $k$, then $n+1\le(k+1)!(T_k+1)$. In particular, if every roof is at most $H$, then $n+1\le(H+2)!$. The same distribution bound holds whenever each visibility degree is at most the prescribed height. [Height distribution proof](HeightDistribution.lean)

## Finite upper bounds

The following entries are costs of explicit valid skylines. The OEIS table ends at length 35. Lean checks each height against its degree and each total against the displayed value. Optimality at these lengths is open in this work. [Witnesses](Witnesses.lean)

| Lengths in order | Certified upper bounds in the same order |
| --- | --- |
| 36 through 40 | 126, 132, 136, 140, 142 |
| 41 through 45 | 146, 150, 154, 160, 162 |
| 46 through 50 | 168, 170, 176, 178, 184 |
| 51 through 55 | 186, 194, 198, 198, 206 |

## Verification

The unrestricted construction, its degree counts and the recursion estimates are proved in the paper. Lean verifies the geometric lemmas used in the construction, the distribution theorem and the finite witness bounds. The executable array checker is proved equivalent to the project's exact validity predicate. The original problem statement in the snapshot includes its open theorem. [Geometry](SkylineBlocks.lean) · [Degree checker](SkylineCheck.lean) · [Array checker](ArrayCheck.lean) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a401614.lean)

With Lean 4.33.1 and a prepared checkout of formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, the following command rebuilds the proof files and checks every public theorem for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. Mathlib is pinned at `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
bash verify.sh /path/to/formal-conjectures
```

The Python program constructs skylines and checks their degrees independently by scanning the rational slopes from each roof. The last option calculates the guaranteed recursive construction at large lengths using integer arithmetic, storing the size, maximum height and cost of each subproblem. [Construction and verification program](skyline.py)

```sh
python3 skyline.py --through 360 --extra 1000 2000 5000 --bound 1000000 1000000000000000000
```

An earlier reduction by @masmt555 proved a lower bound of $4n-O(\sqrt n)$ and the consecutive-length inequality for the relaxation in which each height can exceed the corresponding degree. [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/127563)
