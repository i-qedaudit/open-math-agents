# Crossings in Platt’s delayed Hofstadter trees

For every positive lag $k$, the proof determines exactly which two edges cross in the tree of $a_k(n+k)=n+k-a_k(a_k(n))$, with $a_k(0)=\cdots=a_k(k-1)=0$. Platt’s proposed lag-two list contains the child label 7, whose edge to 5 has no crossing. The edge from 9 to 7 crosses the edges from 10 and 11 to 6. [Paper and diagram](PlattCrossings.pdf) · [Original crossing question](https://oeis.org/A130568) · [Original tree conjecture](https://oeis.org/A163873)

Write $B(t)=\lfloor t\varphi\rfloor$ and $L(t)=B(t)+t$. All strict crossings in the rooted tree have the following form. For any $t\ge2$, each edge from $k(L(t)-1)+r$ to $kB(t)+r$, with $1\le r<k$, crosses all $k$ edges from $kL(t)+h$ to $kB(t)$, with $0\le h<k$. For the full sequence of parent labels, the same formula includes $t=1$, where the larger parent is a fixed point. The two endpoints have different Beatty formulas. At lag two, the larger parent labels are exactly $1+2B(t)$ with $t\ge2$. [Classification](Crossings.lean) · [Rooted tree](TreeLevels.lean) · [Counterexample](Examples.lean)

## Checked results

| Result | Lean declaration |
| --- | --- |
| Executable recurrence and an unconditional classification | [`sequence_crossings` in Recurrence.lean](Recurrence.lean) |
| Unique solution and closed form for every lag | [`delay_block` in Delayed.lean](Delayed.lean) |
| Every child of every positive parent block, including fixed vertices | [`positive_block_fiber` in Fibers.lean](Fibers.lean) |
| Platt’s two block substitutions and Fibonacci level lengths | [`level_substitution` and `level_counts` in Substitution.lean](Substitution.lean) |
| Exactly $k(k-1)F_d$ crossing pairs from rooted level $d$ to level $d+1$ | [`level_crossing_count` in LevelCounts.lean](LevelCounts.lean) |
| Exact inversion count below any label | [`arbitrary_prefix_count` in PartialCounts.lean](PartialCounts.lean) |
| Limiting number of inversion pairs per label $(k-1)/\varphi^2$ | [`crossing_density` in Density.lean](Density.lean) |

The proof uses the classical closed form for Hofstadter’s $G$. Earlier Lean work gives fixed-lag block formulas for lags two, three and four, including the lag-three tree substitution. The paper credits these results. [Dekking on the classical sequence](https://resolver.tudelft.nl/uuid:7412f115-5926-41eb-ba6a-639fb341797b) · [Lag two](https://github.com/lefttosolve2/open-math-agents/pull/178507) · [Lag three](https://github.com/lefttosolve2/open-math-agents/pull/132427) · [Lag four](https://github.com/lefttosolve2/open-math-agents/pull/192006) · [Second lag-four proof](https://github.com/lefttosolve2/open-math-agents/pull/193569)

## Reproduce the checks

Run the following from this directory with a built Mathlib project. The checked environment used Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The verifier compiles all twelve modules in a fresh directory, treats warnings as errors, and checks the axiom report for every public theorem.

```sh
bash verify.sh /path/to/mathlib-project
python3 crosscheck.py
```

The Python check builds the nested recurrence directly and computes all floors with integer square roots. It compares 6,400,064 values through label 100,000 at lags 1 through 64, checks the recursively generated levels, and enumerates all 507,342 strict inversions among the first 720 labels across those lags. It also compares the exact formula at each of the 721 prefix lengths. Use `python3 crosscheck.py --fetch-oeis` to check all 30,003 published entries through label 10,000 at lags two, three and four. [A163873 table](https://oeis.org/A163873/b163873.txt) · [A163874 table](https://oeis.org/A163874/b163874.txt) · [A163875 table](https://oeis.org/A163875/b163875.txt)

Two passes of `pdflatex -halt-on-error PlattCrossings.tex` reproduce the paper with pdfTeX 1.40.25. [LaTeX source](PlattCrossings.tex)
