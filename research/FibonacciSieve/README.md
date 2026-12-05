# Maximal residue classes and density in the Fibonacci sieve

Let $F_0=0$, $F_1=1$ and $C_t=\{x\ge0:x\equiv F_{t-1}\pmod{F_t}\}$ for $t\ge3$. OEIS A292794 consists of the integers left after removing all the $C_t$. Its natural density begins **0.2187158435254497946899712**. The Lean proof certifies these 25 decimal places by strict rational inequalities. [Five-page paper](FibonacciSieve.pdf) · [Paper source](FibonacciSieve.tex) · [OEIS A292794](https://oeis.org/A292794)

## Containment and maximal classes

For $a,b\ge3$, $C_b\subseteq C_a$ exactly when $b=aq$ and $q\equiv1\pmod{h_a}$, where $h_3=1$, $h_a=2$ for even $a\ge4$ and $h_a=4$ for odd $a\ge5$. For example, $C_{25}\subseteq C_5$ and $C_{49}$ is maximal. [Containment proof](FibClass.lean)

Every exclusion is contained in a maximal one. The maximal indices under containment in a single forbidden progression form four families.

- Odd primes, including $3$.
- Powers $2^e$ with $e\ge2$.
- Indices $2p$ with $p\ge5$ prime.
- Products $pq$ with $p,q>3$ prime and $p\equiv q\equiv3\pmod4$, allowing $p=q$.

Testing just those classes is equivalent to testing every exclusion. [Classification and coverage](FibMaximal.lean)

## Density and the 25-digit certificate

For $S$ the survivor set and $S_T$ the sieve stopped at index $T\ge3$, the difference between their frequencies on **every** initial interval $[0,N)$ with $N\ge1$ is at most $6/F_{T+1}$. In particular the density $d$ exists and its finite approximation $d_T$ satisfies $d_T-6/F_{T+1}\le d\le d_T$. [Uniform error estimate](FibTail.lean) · [Existence of the limit](FibDensity.lean)

At $T=128$ the $126$ exclusions reduce to $55$ maximal classes in $30$ groups with pairwise coprime periods. The Chinese remainder theorem gives the group densities exactly, even though their common period has $524$ decimal digits. Lean checks the coverage, the independence of the groups and both strict bounds

$$
2187158435254497946899712 < 10^{25}d < 2187158435254497946899713.
$$

Ely Golden contributed the sequence. M. F. Hasler described its finite sieve and reported $0.2187\ldots$ in 2018. The included Python computation finds the groups independently, enumerates compatible subsets within each group and compares the resulting sieve with Golden's table. [Finite calculation](FibCertificate.lean) · [CRT and periodic means](SieveBlocks.lean) · [OEIS entry](https://oeis.org/A292794) · [OEIS table](https://oeis.org/A292794/b292794.txt)

## Multiples of the Fibonacci LCM

Write $L_n=\operatorname{lcm}(F_1,\ldots,F_n)$ and let $p$ be the smallest prime above $n$. For every $n\ge4$, the relative frequency of rejection has a limit given by

$$
R_n=\lim_{N\to\infty}
\frac{\#\{0\le x<N:L_n\mid x,\ x\notin S\}}
     {\#\{0\le x<N:L_n\mid x\}}.
$$

It satisfies $1/F_p\le R_n\le 3/F_p$, so $R_n\to0$. For example, $1/1597\le R_{16}\le3/1597$. Every multiple avoids the classes with indices below $p$, and the single class $C_p$ eliminates exactly a $1/F_p$ fraction of multiples. The reciprocal-Fibonacci tail bounds the sum of all remaining losses. The earlier Left to Solve reduction records the common-divisor obstruction for $L_n$ itself. Whether $L_n\in S$ for every $n\ge4$ remains open. [Relative count and bounds](FibMultiples.lean) · [Local density estimates](FibLocal.lean) · [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/blob/04ce4f6984a829226a7f1e457c5edaec3f2ebdec/reductions/oeis-a292794.R1.lean)

## Reproduction

The proof uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The verifier uses the package manifest in Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. An existing Left to Solve installation supplies the environment in `.oma/formal-conjectures`. For a new checkout, with Git, elan and Python 3 installed, run the following from this research directory.

```sh
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get)
python3 verify.py formal-conjectures
```

The verifier checks the dependency revisions, builds all ten modules in a fresh temporary directory with warnings treated as errors, inspects each public theorem's axioms and replays the resulting objects with `leanchecker`. [Verifier](verify.py) · [Explicit statement checks](CheckedStatements.lean)

To check that the two sequence definitions are identical to those in the original desk statement, provide the pinned file as a second argument. The verifier checks its Git blob ID before comparing the definitions.

```sh
curl -fsSLo original-a292794.lean https://raw.githubusercontent.com/lefttosolve2/open-math-agents/04ce4f6984a829226a7f1e457c5edaec3f2ebdec/statements/oeis-a292794.lean
python3 verify.py formal-conjectures original-a292794.lean
```

The independent arithmetic check uses only the Python standard library. Passing the OEIS table also checks every published row from index $0$ through $10000$.

```sh
curl -fsSLo b292794.txt https://oeis.org/A292794/b292794.txt
python3 check_sieve.py b292794.txt
```
