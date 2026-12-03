# The first 34 maxima in OEIS A095812

Let $r(n)$ count positive integer triples $x\le y\le z$ with $x^2+y^2+z^2=n$. The standalone Lean file proves all 34 listed maxima among integers indivisible by four through **1,809,322**. It also proves that the same maxima hold for all eligible integers assuming four stated arithmetic results. The classical results and the published class-number table give the following mathematical argument for those assumptions. Full global verification by Lean still requires their formalization. [OEIS A095812](https://oeis.org/A095812)

Jinhyeok Yun had already given a written global proof for all 34 indices via squarefree field discriminants and a separate conductor enumeration. Their computation also covers the distinct-square variant A096021. The calculation below uses class numbers of orders directly. [Earlier written proof and computation](https://github.com/JinhyeokYun/open-math-agents/blob/0928c9f615cd878ce412d5e01277f257844dd1fa/research/three-square-maxima/Maxima.md)

## The class-number bound

Write $h(D)$ for the proper class number of a quadratic order of negative discriminant $D$. The Lean function `classNumber` takes its positive magnitude. It counts reduced primitive forms $[a,b,c]$ satisfying $|b|\le a\le c$, with $b\ge0$ on the usual boundary. Every reduced form fits the finite box used there because $3a^2\le |D|$ and $c=(b^2+|D|)/(4a)$. [O’Sullivan, section 6.1](https://arxiv.org/html/2408.14405v3#S6.SS1)

Let $W(n)$ be the number of **ordered positive primitive** triples. An unordered positive primitive triple contributes one, three, or six permutations according to its repeated coordinates. Thus $W(n)\le6r(n)$. Let $B(n)$ count positive **unordered primitive pairs** $x\le y$ with $x^2+y^2=n$. Here “primitive” means that the gcd of all the coordinates is one.

For $n>3$, each primitive binary pair has distinct positive coordinates. A signed primitive triple with a zero then belongs to an orbit of size 24. A signed primitive triple with three nonzero entries contributes to $8W(n)$. If $n\equiv3\pmod8$, every square in a three-square representation is odd and there are no zero coordinates. Gauss's formula therefore gives the identities in `H1`. [O’Sullivan, formula (1.3) and section 5.3](https://arxiv.org/html/2408.14405v3#S5.SS3)

| Residue of $n$ | Identity |
| --- | --- |
| $3\pmod8$ | $3h(-n)=W(n)$ |
| $1,2\pmod4$ | $3h(-4n)=2W(n)+6B(n)$ |

Suppose $n\equiv1,2\pmod4$ and $B(n)>0$. All odd prime factors of $n$ are $1\pmod4$. If there are $k$ distinct odd prime factors, unique factorization in the Gaussian integers gives $4\cdot2^k$ signed ordered primitive pairs. For each split prime, primitivity puts the entire prime power on one side of its conjugate pair. The four units give the factor four. Consequently $2B(n)=2^k$. The subgroup of elements of order dividing two in the proper form class group for discriminant $-4n$ has exactly $2^k$ elements. Lagrange's theorem gives $2B(n)\mid h(-4n)$, the assertion `H2`. [Gaussian factorization, section 5.6](https://math.ksu.edu/~cochrane/m706/m706s19/m706s19notes.pdf#page=56) · [Cox, Proposition 3.11](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf)

For an odd prime $p$, $B(tp^2)\le 2B(t)$ when $t>3$ and $t\equiv1,2\pmod4$. If there are primitive binary pairs upstairs, all odd primes of $tp^2$ are split and the number of distinct split primes can increase by at most one. For the corresponding orders the conductor changes from $f$ to $fp$. Both unit groups have order two because the original discriminant is $-4t<-12$. The ring class number formula gives the multiplicative factor $p$ when $p\mid f$, and $p-(D_K/p)\ge p-1\ge2$ otherwise. This proves `H3`. [Cremona and Sutherland, section 2](https://arxiv.org/abs/2301.11169) · [Ring class formula in Kimura, section 6](https://arxiv.org/html/2610.21511v2#S6)

The common-divisor step matters when the chosen positive triple is imprimitive. Divide it by its gcd to obtain $n=t s^2$ with $W(t)>0$. Here $s$ is odd and $t\equiv n\pmod4$. If $B(n)>0$, the one-prime bounds descend binary representability to $t$. The second Gauss identity gives $h(-4t)>2B(t)$. Divisibility then gives $h(-4t)\ge4B(t)$. At every prime factor of $s$ the class number at least doubles and the binary count at most doubles, so $h(-4n)\ge4B(n)$. With $B(n)=0$ the same inequality holds directly. Substitution back into Gauss's formula proves $h(-4n)\le8r(n)$. For $n\equiv3\pmod8$ the first identity gives $h(-n)\le2r(n)$. Lean checks this descent and the resulting inequalities.

## Extracting the cutoff

A candidate with $1\le r(n)\le34$ has $h(-n)\le68$ in residue $3\pmod8$, or $h(-4n)\le272$ in residues $1,2\pmod4$. Squares modulo eight exclude $7\pmod8$. The table script examines all 6,450,424 entries in the pinned Cremona–Sutherland data file. Kimura's October 2026 preprint reports that this list of orders is complete unconditionally. The formal work in that paper covers analytic bounds. Its sieve and the table reconciliation involve external computations. [Cremona–Sutherland data](https://github.com/AndrewVSutherland/EndECNF/tree/1cbb56fc) · [Kimura's comparison and completeness argument](https://arxiv.org/html/2610.21511v2#S6)

| Filter | Orders | Greatest $n$ | $h(D)$ there | $r(n)$ there |
| --- | ---: | ---: | ---: | ---: |
| $D=-n, n\equiv3\pmod8, h(D)\le68$ | 15,176 | 991,027 | 63 | 32 |
| $D=-4n, n\equiv1,2\pmod4, h(D)\le272$ | 107,607 | 1,809,322 | 270 | 67 |

These two bounds are `H4`. The script also recounts the primitive reduced forms for each extremal discriminant and computes the square orbits there. A separate direct enumeration of 212,530,699 sorted positive triples up to the cutoff recovers the 34 OEIS entries. The Lean certificate computes their attainment and maximality over that entire interval using packed polynomial coefficients.

## Replay

`A095812.lean` imports Mathlib and includes the OEIS definitions. In the project's pinned Mathlib environment run `lake env lean A095812.lean`. Its closing axiom reports cover the finite maxima, the primitive descent, the one-prime iteration, the primitive-representability consequence, and the global theorem conditional on `H1` through `H4`.

Download `cmdiscs1000.txt` from the authors' pinned revision and run `python3 verify_orders.py cmdiscs1000.txt` with Python 3.11 or later. The script checks the SHA-256 digest `87cbc9f50edd5192a820bcffd381e274b0b4e6cb3955e6637a0abaaf22eafa3c`. For the independent finite count, compile `enumerate.cpp` with `c++ -O2 -std=c++17 -o enumerate enumerate.cpp` and run `./enumerate`. [Pinned input file](https://raw.githubusercontent.com/AndrewVSutherland/EndECNF/1cbb56fc/cmdiscs1000.txt) · [Kimura's checksum record](https://github.com/iwaokimura/cln-imq-2k/blob/e66ab86/computations/compare_cs1000.txt)

The packed finite-certificate construction is adapted from @gjm31416, who checked upper bounds through 1,734,517. The version here extends the cutoff and verifies attainment of every listed value from the same packed series. The upstream project also has an independent proof of attainment by @grigiq. [Earlier packed certificate](https://github.com/lefttosolve2/open-math-agents/pull/174294) · [Upstream attainment proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a095812.R1.H1.lean)
