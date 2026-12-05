# Branching and crossings at arbitrary nesting depth in Platt’s trees

Daniel Platt’s 2009 conjecture concerns a sequence with two independent positive parameters, the delay $k$ and the number $p$ of nested calls. It starts with $k$ zeros and satisfies $a(n+k)=n+k-a^{\circ p}(n)$. The five-page paper proves the tree construction for every $k,p$, gives the endpoints of every crossing, and counts crossings by level or by label. [Paper](PlattNesting.pdf) · [Original conjecture](https://oeis.org/A165565)

The delay-one functions $F_p$ increase pointwise with $p$. At longer delays, increasing the depth can decrease a term. Write $n=kq+r$ with $0\le r<k$. The inequality $a_{k,p}(n)>a_{k,p+1}(n)$ holds exactly when $r>0$ and $q=p+3+i(i+1)/2$ for some $1\le i\le p+1$. Each excess equals $r$. The resulting list has exactly $(p+1)(k-1)$ labels. For instance, at delay two the only reversals between depths two and three are at 13, 17 and 23. [Rocq proof](DelayedOrder.v) · [Published unit-delay ordering](https://arxiv.org/abs/2610.35994)

If $R(n)$ counts the strict parent-label inversions $i<j<n$, the crossing density is $(k-1)(1-\alpha_p)$, where $\alpha_p+\alpha_p^p=1$. For every $k>1$, the discrepancy of $R(n)$ from its linear approximation is bounded exactly at depths 1 through 4. The analytic Lean theorems prove the transfer from the unit function. The unit limit and the classification of its discrepancy come from Letouzey. [Discrepancy transfer](Discrepancy.lean) · [Limit transfer](LimitTransfer.lean) · [Unit discrepancy](https://arxiv.org/abs/2502.12615)

The accepted Left to Solve proof treats depth three at all delays. The depth-two Beatty description gives a second antecedent. The paper credits both, along with the unit-delay preimage and ordering results used here. This research branch contains the two-parameter result. [Three-call proof](https://github.com/lefttosolve2/open-math-agents/pull/91279) · [Two-call proof](https://github.com/i-qedaudit/open-math-agents/tree/0781988e879085a3b9a2c995beee2d44c462c235/research/PlattCrossings)

## Reproduce the proofs

The Lean development uses $d=p-1$ in the namespace `NestedPlatt`. The recurrence and block formula are `seq_hasRecurrence`, `recurrence_unique` and `sequence_iterates`. The tree, the endpoints of crossing edges, the prefix count and the level substitution appear as `positive_fiber`, `all_inversions`, `rooted_inversions`, `prefix_count` and `level_substitution`. The first rank gives initial self-loop inversions. Ranks at least two give exactly the proper crossings in the rooted tree. At delay one every crossing group is empty. [Recurrence](NestedRecurrence.lean) · [Block formula](BlockDilation.lean) · [Tree](BranchGrammar.lean) · [Crossing ranks](CrossingRanks.lean) · [Counts](CrossingCount.lean) · [Rooted levels](LevelBoundaries.lean) · [Substitution](LevelWords.lean)

Run the Lean verifier from this directory with an existing Mathlib project. The checked versions are Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. It compiles all 13 modules in a fresh directory with warnings treated as errors, then audits all 139 theorems. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.

```sh
bash verify.sh /path/to/mathlib-project
```

The Rocq proof uses $p$ for the actual depth. It proves the delayed recurrence, uniqueness, the exact exceptions, their size and the excess at every reversal. The verifier builds the required nine source files from Letouzey’s pinned commit `de2bc29a0b3a7dc1f57baf1131353856ee74ddf7`, compiles the new proof and runs the independent `coqchk` kernel checker. All 22 local assumption reports are closed. The tested compiler is Coq 8.18.0. Only the standard library is needed for this subset. [Pinned unit proofs](https://github.com/letouzey/hofstadter_g/tree/de2bc29a0b3a7dc1f57baf1131353856ee74ddf7)

```sh
git clone https://github.com/letouzey/hofstadter_g.git
bash verify-rocq.sh ./hofstadter_g
```

## Numerical checks

The standard-library Python program evaluates the original recurrence directly. On depths 1–12 and delays 1–16 it checked 3,840,192 values, the ordered level construction, and all 171,830 inversions among the first 480 labels of each sequence. It also checked all 92,352 prefix counts. On depths 1–48 and delays 1, 2, 3, 5, and 8, it compared 785,776 adjacent-depth values and found precisely the predicted 17,136 reversals. The OEIS option checks every index from 0 through 10,000. [Direct calculations](crosscheck.py) · [OEIS table](https://oeis.org/A165565/b165565.txt)

```sh
python3 crosscheck.py
python3 crosscheck.py --fetch-oeis
```

Two passes of `pdflatex -halt-on-error PlattNesting.tex` reproduce the PDF with pdfTeX 1.40.25. [LaTeX source](PlattNesting.tex)
