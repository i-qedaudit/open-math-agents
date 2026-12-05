# Prime bands and finite fibers of the totient-divisor gap

For $n\ge 2$, let $a(n)$ be the minimum of $|n-d\varphi(d)|$ over divisors $d>1$ of $n$. Pierre Colmant’s Conjectures 1.18 and 1.25 concern two kinds of repetition in this sequence. [Chapter 1 of the monograph](https://doi.org/10.5281/zenodo.24661515) · [OEIS A396605](https://oeis.org/A396605) · [Five-page proof](TotientDistance.pdf)

## Prime bands

Fix a prime $q$. An exceptional index satisfies $a(n)=n-q(q-1)$ and has no representation $n=qr$ with $r$ prime. Above $q^3$, the equation holds exactly at products $qr$ with $r$ prime. This proves the cubic cutoff in Conjecture 1.18. For every odd prime $q$ the bound is attained. For $q=2$ the only exception is $n=2$.

For $q\ge 7$ and $2n>q^2(q-1)$, the exceptional indices are exactly the products $qrs$ with primes $r\le s\le q$. Consequently, the second-largest exception is $q^2p$ with $p$ the preceding prime. For $q=7$ the full exceptional set is $\{42,56,147,175,245,343\}$. [Upper-range classification](UpperBand.lean) · [Two largest exceptions](BandExtrema.lean)

## Positive fibers

Write $F(v)=\{n\ge2:a(n)=v\}$ and let $\tau(v)$ count the positive divisors of $v$. Each minimizing divisor $d$ divides $v$, so $n=d\varphi(d)\pm v$. The minus sign can yield an index only when $d>\sqrt v$. These constraints give $n\le v^2$ and

$$
|F(v)|\le \tau(v)-1+\lfloor\tau(v)/2\rfloor\qquad(v\ge1).
$$

Equality with Colmant’s original bound $2(\tau(v)-1)$ holds exactly at odd primes for $v\ge2$, as conjectured in 1.25. On the full positive domain, $v=1$ is also an equality case because $F(1)$ is empty. [Fiber proofs](PrimeFibers.lean) · [Statements using integer absolute value and set cardinality](CheckedStatements.lean)

## Replay

Use Lean 4.33.1 and an initialized checkout of formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run

```sh
python3 -B verify.py /path/to/formal-conjectures
python3 -B check_values.py
```

The verifier checks dependency revisions, compiles the nine modules in a fresh directory, audits the axioms of all 55 public theorems, and replays each module with `leanchecker`. [Pinned Lean project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

The independent divisor sieve computes every gap through index 1,000,000, checks the exceptional indices in that range and checks all 1,000 complete positive fibers through $v=1000$. It reproduces the 999 published OEIS rows and the 9,999 rows in Colmant’s reference table. To compare downloaded copies byte for byte, pass the OEIS file and then Colmant’s file to `check_values.py`. [OEIS table](https://oeis.org/A396605/b396605.txt) · [Colmant’s table](https://zenodo.org/api/records/24640142/files/b396605.txt/content)

The manuscript builds in two pdfLaTeX passes. [LaTeX source](TotientDistance.tex)
