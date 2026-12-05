# The odd and even excesses of late-growing permutations

A permutation of `1,…,m` is late-growing when the sum of its first $k$ entries is at most $k(m+1)/2$ for every $k$. Write $a(m)$ for the number of these permutations and $r_m=a(m)/(m-1)!$. Shah and Kiselev observed that at large even sizes the excess $r_m-1$ looks smaller than at either neighboring odd size. Their footnote records a bound of order $\log(m)/m$. The convergence $r_m\to1$ for odd sizes already has a formal proof. [Shah and Kiselev, footnote 4](https://arxiv.org/pdf/2610.35779#page=3) · [Earlier formalization](https://the-omega-institute.github.io/trureturing-mdbook/Problems/shah-kiselev-2026-late-growing-ratio-limit.html) · [OEIS A147681](https://oeis.org/A147681)

The manuscript determines the first correction on each subsequence. Let $d_s$ be the density at zero of a sum of $s$ independent uniforms on $[-1/2,1/2]$, with $d_1=1$. Then

$$
\lim_{m\to\infty,\ m\text{ odd}}m(r_m-1)=\sum_{s\ge1}\frac{d_s}{s},
\qquad
\lim_{m\to\infty,\ m\text{ even}}m(r_m-1)=\sum_{s\ge1,\ s\text{ even}}\frac{d_s}{s}.
$$

| Alphabet size | Certified interval for the coefficient of $1/m$ |
| --- | --- |
| Odd | $(3.20299, 3.20315)$ |
| Even | $(1.27556, 1.27573)$ |

Only even-sized zero-sum blocks survive on the even alphabets. The single letter zero alone contributes 1 to the odd constant, and all the other contributions to their difference are nonnegative. Hence $r_{2k}<\min(r_{2k-1},r_{2k+1})$ for every sufficiently large $k$. The result gives an eventual comparison between opposite parities. Monotonicity within either parity is a separate question. [Manuscript](LateGrowingExcess.pdf) · [TeX source](LateGrowingExcess.tex)

## What Lean checks

The source definition of a late-growing word is linked by a bijection to nonnegative centered words. Lean checks the marked-letter bijection, the exact factorial recurrence for arbitrary zero-sum alphabets, the uniform bound on their normalized counts, the negligible contribution of reducible subsets of each fixed size, the forbidden parity, the one- and two-letter counts, and the passage from local probabilities to both limits and the strict comparison. [Permutation definition](LatePermutations.lean) · [Counting identity](PointedRecurrence.lean) · [Fixed-size error](LocalWeights.lean) · [Parity and pairs](LatticeParity.lean)

The final Lean theorem takes two arithmetic results as hypotheses. One gives a uniform bound for small subset sizes, and the other gives each allowed fixed-size local limit on the odd and even subsequences. Sections 2 and 3 of the manuscript prove them by pairing letters and counting bounded compositions. The interval calculation uses the Fourier estimates in section 4 and exact rational arithmetic in Python. [Final Lean theorem](FirstCorrection.lean) · [Numerical verifier](check_excess.py)

## Reproduce the checks

Use Lean 4.33.1 and a Lake project containing Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The setup used formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The verifier compiles into a fresh temporary directory, runs the Lean kernel checker, and audits every public theorem.

```sh
bash verify.sh /path/to/formal-conjectures
python3 check_excess.py
```

The optional `--oeis-table PATH` reads a downloaded two-column table. The checker counts prefix-constrained words directly through $m=13$, checks the recurrence on every zero-sum subalphabet in that range, enumerates pair occupancy classes through $m=15$, checks the coefficient formula on small grids, and encloses the two infinite series using 512 exact densities and rigorous tail bounds. [OEIS table](https://oeis.org/A147681/b147681.txt)
