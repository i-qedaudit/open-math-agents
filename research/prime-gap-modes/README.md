# Which residues lead in OEIS A182126?

For three consecutive primes $p=p_n$, $r=p_{n+1}$ and $q=p_{n+2}$, OEIS A182126 records $a(n)=pr\bmod q$. The conjecture asks whether every most frequent value among $a(1),\ldots,a(x)$ is divisible by 120 whenever $x>10^9$. Ties count. The source indexes primes starting at 1. [OEIS A182126](https://oeis.org/A182126) · [Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/182126.lean)

## Lean results

Write $G(n)=(q-p)(q-r)$. Then $a(n)=G(n)\bmod q$. Call an index a wrap when $G(n)\geq q$, and write $W(x)$ for the number of wraps among the first $x$ indices. Each wrap implies $\sqrt q\leq q-p$, hence $1\leq 2(\sqrt q-\sqrt p)$. The two-step sum telescopes and gives

$$W(x)\leq 4\sqrt{p_{x+2}}.$$

Chebyshev's lower bound on the prime counting function implies $W(x)=o(x)$. For every value $v$, the absolute difference between its residue count and its gap-product count is at most $W(x)$. Every raw occurrence of 120 survives reduction. The proof checks the possible small primes directly in Lean.

The project reduction proves the full conjecture from two explicit hypotheses. The first requires a raw-count lead for 120 over every nonmultiple for $10^9 < x \leq 10^{10}$. The second requires a lead at each square $j^2$ for $j\geq 100000$. A potentially different multiple of 120 can supply that lead at each checkpoint. Its margin pays for modular wraps and the $2j+1$ intervening observations. The infinite checkpoint inequality remains open. [Project reduction](../../reductions/OeisA182126.conjecture1.R1.lean)

From the repository root, run the project setup and then run the following to rebuild all proofs with the pinned Lean toolchain. The audit prints the axiom dependencies of 21 theorems.

~~~sh
bash research/prime-gap-modes/verify.sh
~~~

## Results from the integer sieve

The sieve updated both histograms at every index. It tested every prefix in the two intervals below. Each minimum is the lead of the raw count of 120 over the largest raw count of any nonmultiple of 120. Comparing its square with $16p_{x+2}$ at the right endpoint verifies the finite margin throughout the interval.

| Inclusive interval | Smallest lead | First prefix attaining it | Final prime $p_{x+2}$ |
| --- | ---: | ---: | ---: |
| 1,000,000,001 to 2,000,000,000 | 1,777,373 | 1,000,000,416 | 47,055,833,533 |
| 2,000,000,001 to 10,000,000,000 | 3,482,469 | 2,000,000,280 | 252,097,800,637 |

Throughout the full interval, the largest of the actual counts of 120 and 240 beat every other multiple by at least 2,064,184 and every nonmultiple by at least 1,777,373. Those two values first tied at prefix 6,164,178,766. The first strict lead by 240 occurred at 6,164,178,795. The final tie occurred at 6,164,179,112. At ten billion, the counts were 150,947,374 for 240 and 149,883,369 for 120. The most frequent nonmultiple was 96 with 133,229,307 occurrences. There were 13 wraps through ten billion, the last at index 61.

These finite results come from a C++ computation. The Lean reduction retains the finite margin as a hypothesis. The wrap bound and density theorem have unconditional Lean proofs. Earlier desk note 978992 describes the divisor-pair approach and computations through 1.05 billion. The OEIS entry records a larger computation for the separate conjecture about wrap indices. [Project notes](https://lefttosolve.com/p/OeisA182126.conjecture1) · [OEIS comments](https://oeis.org/A182126)

## Reproduce the sieve

The run used C++17 and primesieve 12.0. From this directory, the first run uses a second implementation in Python to check the first 10,000 published terms and the minimum leads through prefix 20,000. The second run recreates the four recorded measurement rows. The arguments are the last prefix to enumerate and the first prefix on which to measure leads. Both runs count sequence terms starting at index 1. [primesieve source](https://github.com/kimwalisch/primesieve/tree/v12.0)

~~~sh
g++ -O3 -std=c++17 scan.cpp -lprimesieve -pthread -o /tmp/a182126-scan
curl -fsS https://oeis.org/A182126/b182126.txt -o /tmp/a182126-bfile.txt
/tmp/a182126-scan 20000 2 > /tmp/a182126-small.jsonl
python3 check_small.py /tmp/a182126-small.jsonl /tmp/a182126-bfile.txt
/tmp/a182126-scan 10000000000 1000000001 > /tmp/a182126-full.jsonl
diff -u measurements.jsonl /tmp/a182126-full.jsonl
~~~
