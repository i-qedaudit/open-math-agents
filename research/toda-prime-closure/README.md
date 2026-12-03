# Bounds for Toda primes and a prime-generation problem

Let \(T(n)\) be the set of odd primes \(p\) such that \(p-1\) divides \(4n\) and \(p\) is coprime to \(4n/(p-1)\). McKean's Conjecture 1.3 asks whether every positive integer has at least two members of \(T(n)\). The Lean file proves the following unconditional bounds. [McKean, *Toda primes*](https://arxiv.org/abs/2511.19744)

| Result | Range |
| --- | --- |
| Every positive \(n\) has two distinct Toda primes | \(n\le 2^{1534}\) |
| Every positive \(n\) has a Toda prime different from 5 | \(n\le 2^{26254}\) |
| Among the first \(X\) positive integers, at most \(X/2^{1533}\) have fewer than two Toda primes | Every positive \(X\) |

## The prime that certifies a whole interval

Call a positive integer \(a\) regular if it is odd and squarefree and every prime divisor \(q\) of \(a\) satisfies \(q-1\mid 4a\). If \(a\nmid n\), take the least prime divisor \(p\) of \(a/\gcd(a,n)\). Squarefreeness gives \(p\nmid n\). Every prime divisor of the quotient is at least \(p\), so that quotient is coprime to \(p-1\). Cancelling it from \(p-1\mid4a\) gives \(p-1\mid4\gcd(a,n)\). Hence \(p\) belongs to \(T(n)\). The lemma about the least prime divisor works with any multiplier in place of 4.

Two coprime regular integers therefore give two distinct Toda primes whenever neither divides \(n\). The certificate constructs two such integers \(A,B\).

| Product | Prime excluded | Number of factors | Largest factor | Floor of binary logarithm |
| --- | ---: | ---: | ---: | ---: |
| \(A\) | 5 | 1,293 | 9,999,053 | 26,254 |
| \(B\) | 3 | 84 | 9,810,791 | 1,534 |

Every exception to the two-prime assertion is a multiple of \(A\) or \(B\). This bounds the number of exceptions through \(X\) by \(\lfloor X/A\rfloor+\lfloor X/B\rfloor\), which gives the proportion in the table. The Lean proof checks the primality of every listed factor, verifies each predecessor division, checks the two products are coprime and proves both interval claims.

## The remaining infinitude question

Start with the least class of odd primes other than 5 closed under the following rule. Adjoin \(p\) whenever \(p-1\) divides four times a product of distinct primes already present. The empty product supplies 3. A prime is in this class exactly when it divides a regular integer coprime to 5. Every finite set of such primes can be realized in a single such integer by taking squarefree common multiples.

The assigned Toda-prime step is equivalent to this class being unbounded. It is also equivalent to the existence of a Toda prime different from 5 for every positive integer. Failure is equivalent to the existence of a greatest regular integer coprime to 5 under divisibility. The least-prime-divisor lemma supplies a witness against any proposed greatest integer that misses a member. The infinitude question remains open. The upstream reduction by @SulkBash described the prime-generation interpretation. The next upstream reduction by @dogaozden identified the ten-prime seed in the assigned step. [First reduction](https://github.com/lefttosolve2/open-math-agents/blob/a6b07d0e81cc3e280c343b219e0d33a31876acfa/reductions/arxiv-2511.19744.R2.lean) · [Seed reduction](https://github.com/lefttosolve2/open-math-agents/blob/a6b07d0e81cc3e280c343b219e0d33a31876acfa/reductions/arxiv-2511.19744.R2.H2.R1.lean)

Ford studies the class \(P'\) generated from \(2,3,7,13,43\) by adjoining primes whose predecessors are squarefree and whose predecessor prime factors already belong to the class. Lean proves that every odd prime in \(P'\) belongs to the class above, so infinitude of \(P'\) would suffice for the assigned step. Ford's upper bound for these thin sets leaves their infinitude open. [Ford, *Sieving very thin sets of primes, and Pratt trees with missing primes*, pp. 1–3](https://www.ford126.web.illinois.edu/wwwpapers/recurs.pdf)

## Reproduction

The standalone file imports Mathlib. The pinned formal-conjectures revision uses Lean 4.33.1. The final 21 axiom reports cover the structural results, arithmetic certificate, interval bounds and counting bounds. The certificate uses kernel reduction. [Pinned environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
lake env lean TodaPrimes.lean
c++ -std=c++17 -O2 enumerate.cpp -o enumerate
./enumerate 10000000 avoiding-five.txt 5
./enumerate 10000000 avoiding-three.txt 3
python3 verify.py TodaPrimes.lean avoiding-five.txt avoiding-three.txt
```

The C++ sieve enumerates both classes up to ten million by factoring each predecessor. The Python verifier independently uses trial division to test primality and compares every sieve entry, modular inverse and final product to the Lean source. The formal bounds depend only on the arithmetic of the displayed entries.
