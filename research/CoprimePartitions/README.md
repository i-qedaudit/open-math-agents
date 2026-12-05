# Coprime lengths of integer partitions

Let $a(n)$ count the partitions of $n$ whose number of parts is coprime to $n$, and let $p(n)$ be the ordinary partition number. For every $0<s<1/2$, the normalized ratio satisfies

$$
\frac{n\,a(n)}{\varphi(n)p(n)} = 1+O_s(n^{-s}).
$$

This proves Conjecture 12.8 in chapter 12 of Pierre Colmant’s *Recherches sur les suites d’entiers*. Vladeta Jovovic introduced the sequence in 2005. [Conjecture, p. 79](https://doi.org/10.5281/zenodo.24661515) · [OEIS A102628](https://oeis.org/A102628) · [Four-page proof](CoprimePartitions.pdf)

## The finite estimate

Write $A(n;q,t)$ for the number of partitions whose length plus $t$ is coprime to $q$. For $n\ge2$, $q\ge1$, and $t\ge0$,

$$
\left|A(n;q,t)-\frac{\varphi(q)}{q}p(n)\right|
\le 2^{\omega(q)}\bigl(p(n)-p(n-2)\bigr).
$$

Fixing all parts of size at least three leaves a family in which the possible lengths are consecutive and each occurs once. Each family contains exactly one partition with no part equal to two. Marking a distinct part size in such a partition gives an injection into all partitions with one extra bit, which records the marked size’s parity. Together with elementary counting bounds, this shows that the fraction containing no two is at most $5n^{-r}$ eventually for every $0<r<1/2$.

The relative error for $A(n;q,t)$ is $O_{D,s}(n^{-s})$ uniformly over all positive $q\le n^D$ and all nonnegative shifts $t$, for every fixed $D>0$ and $0<s<1/2$. [Source statements with mathlib types](CheckedStatements.lean) · [Uniform theorem and limit](CoprimeAsymptotic.lean)

## Replay

The proof uses Lean 4.33.1, mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, and an initialized [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).

From this directory, run

```sh
python3 -B verify.py /path/to/formal-conjectures
python3 -B check_counts.py
```

The verifier checks the dependency revisions, compiles the eight modules in a fresh directory, audits the public theorems and replays each compiled module with `leanchecker`. The finite statements use mathlib’s `Nat.Partition` directly. The limit applies as $n$ ranges over all positive integers.

The independent integer check computes the length distribution through $n=1000$ and reproduces the published table’s SHA-256 digest. To compare a local copy byte for byte, give its path to `check_counts.py`. The program also exhaustively checks the partition families through $n=24$ and the shifted discrepancy on 52,480 triples. [OEIS table](https://oeis.org/A102628/b102628.txt) · [Pinned sequence definition](https://github.com/oeis/oeisdata/blob/68da2221a4b58e5334cd46892c412e33ec12effa/seq/A102/A102628.seq)

The manuscript builds in two passes with pdfLaTeX. [LaTeX source](CoprimePartitions.tex)
