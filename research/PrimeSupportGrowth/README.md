# Secondary terms for OEIS A396949

Let $A(X)$ count the positive integers $n\le X$ for which the number of distinct prime factors plus the number of prime factors with multiplicity equals the sum of the distinct prime factors. Write $Y=\log t$, $Z=\log Y$ and $s=\sqrt{t/Y}$. All logarithms are natural. Mohit Dutta proved the leading term $\log A(2^t)\sim sY$ and explicitly asked for a refinement. The paper here proves

$$
\log A(2^t)
=s\left(Y-\frac72 Z+\frac32+2\log(4\log 2)+o(1)\right).
$$

Let $M$ be the greatest $m$ for which the first $m$ primes have $\sum_{j=1}^m(p_j-1)\le t$. Among the members up to $2^t$, the random variable $Y(1-\omega(n)/M)$ converges in probability to $2$. The paper also gives the logarithmic probability for a specified number of prime factors. A multiplicative asymptotic for $A(X)$ remains open. [Proof](PrimeSupportGrowth.pdf) · [TeX source](PrimeSupportGrowth.tex) · [Dutta's paper](https://oeis.org/A396949/a396949.pdf) · [OEIS sequence](https://oeis.org/A396949)

## Scope of the proof

The four-page paper proves the asymptotic and concentration statements using the classical expansion of the sum of the first $m$ primes. The Lean files verify the finite counting bounds and the analytic calculations listed below. The application of the prime-sum expansion, the uniform asymptotic estimate for the number of supports and the final maximization over all integer support sizes are proved in the manuscript. [Axler's prime-sum expansion](https://doi.org/10.5802/jtnb.1081)

| Lean files | Statements checked |
| --- | --- |
| [Source](Source.lean), [FactorBudget](FactorBudget.lean) | Uses the upstream definitions of membership and count. Proves the exponent-budget identity and product bounds at powers of two. |
| [ExponentProfiles](ExponentProfiles.lean), [SupportCounts](SupportCounts.lean) | Counts positive exponent vectors of bounded total and proves binomial upper and lower bounds on the number of members with an exact prime support. |
| [SupportFamilies](SupportFamilies.lean), [PrimeRanks](PrimeRanks.lean) | Partitions the count by support, bounds affordable supports by a finite product, and proves the exact lower bound on the extra cost of omitting $h$ of the first $m$ primes. |
| [Strata](Strata.lean) | Gives upper and lower bounds on the actual count at fixed $\omega(n)=m$, proves its sum over candidate supports, and bounds the number of supports by counting their removed and added primes. |
| [BinomialEntropy](BinomialEntropy.lean), [CutoffExpansion](CutoffExpansion.lean) | Proves the sparse-binomial asymptotic from Stirling's formula and the normalized second-order inversion of the support cutoff. |
| [Saddle](Saddle.lean), [ShellBinomial](ShellBinomial.lean) | Proves the normalized binomial expansion under the stated size and budget estimates, the strict maximum at $u=2$ and the exact gap $u-2-2\log(u/2)$. |

## Reproduction

Run from this directory. The checked project uses Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
bash verify.sh /path/to/formal-conjectures
python3 -B crosscheck.py
pdflatex -halt-on-error PrimeSupportGrowth.tex
pdflatex -halt-on-error PrimeSupportGrowth.tex
```

The verifier compiles all ten proof modules with warnings treated as errors and checks the axiom dependencies of all 41 public theorems. The copy of the source definitions ends immediately after `count`. When the upstream statement is available at the default repository location or supplied as a second argument, the script verifies the original Git blob and compares the definitions byte for byte. [Upstream statement at the pinned revision](https://github.com/i-qedaudit/open-math-agents/blob/f05663db8585040321742e8921492718afb6b614/statements/oeis-a396949.lean) · [Verification script](verify.sh)

The independent exponent enumeration matches the published 10,000 values through 44,060,112,556,875. A direct sieve agrees on all 114 members through 1,048,576. The program also checks the exact finite bounds for cutoffs $2^t$ with $0\le t\le20$. [Numerical checks](crosscheck.py) · [Published integer table](https://oeis.org/A396949/b396949.txt)
