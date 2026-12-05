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

Lean proves both first-order limits for the cardinality of the original set of late-growing permutations. It also proves convergence of both series, the gap of at least one between their sums, and the strict comparison with both neighboring odd sizes for every sufficiently large even size. The final statements have no arithmetic hypotheses. [Main theorems](LateGrowingTheorem.lean) · [Permutation definition](LatePermutations.lean)

The marked-letter bijection gives an exact recurrence on arbitrary zero-sum alphabets. For fixed subset size, an inclusion–exclusion count for bounded tuples and a bound on repeated labels give the local limit. For growing subset sizes, pairing labels bounds the probability of zero sum by $48/(m\sqrt{s})$ for $1\le s\le m/2$. These estimates justify passage from the recurrence to the two infinite series. [Counting identity](PointedRecurrence.lean) · [Fixed-size limits](FixedLatticeLimit.lean) · [Uniform bound](LatticeConcentration.lean) · [Passage to the limit](FirstCorrection.lean)

The decimal enclosures use the Fourier tail estimates in section 4 of the manuscript and exact rational arithmetic in Python. [Numerical verifier](check_excess.py)

## Reproduce the checks

Use Lean 4.33.1 and a Lake project containing Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The setup used formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The verifier compiles into a fresh temporary directory, runs the Lean kernel checker, and audits every public theorem.

```sh
bash verify.sh /path/to/formal-conjectures
python3 check_excess.py
```

The optional `--oeis-table PATH` reads a downloaded two-column table. The checker counts prefix-constrained words directly through $m=13$, checks the recurrence on every zero-sum subalphabet in that range, enumerates pair occupancy classes through $m=15$, checks the coefficient formula on small grids, and encloses the two infinite series using 512 exact densities and rigorous tail bounds. [OEIS table](https://oeis.org/A147681/b147681.txt)
