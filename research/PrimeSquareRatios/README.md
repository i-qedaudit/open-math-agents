# Equal successive ratios of shifted prime squares

Zhi-Wei Sun asked whether two successive-prime ratios of the form $(p_{m+1}^2+k)/(p_m^2+k)$ can coincide for an integer $-2p_m<k\le 2p_m$ and $1\le m<n$. His example is $(k,m,n)=(-9,5,11)$, where both ratios equal $10/7$. [Original conjecture](https://oeis.org/A263399) · [Four-page paper](PrimeSquareRatios.pdf)

**Sun's example is the only one if the later starting prime is at most $4\cdot 10^{18}$, or if the earlier starting prime is at most $77\,999\,996$.** The second range allows every later prime. The unrestricted conjecture remains open.

Write $q=p_n$ and $H=p_{n+1}-p_n$. When $p_m$ is odd, every collision satisfies $64q<H^6$. At a fixed shift, $q<(|k|+2)H^2$. Consequently the number of distinct later primes below $X$ that occur in any collision is $O(X^{5/6})$, and it is $O_k(\sqrt X)$ at a fixed shift. In particular, the later primes in collisions have relative density zero among the primes.

| Proof file | Result |
| --- | --- |
| [GapAlgebra.lean](GapAlgebra.lean) and [GapBounds.lean](GapBounds.lean) | Divisor identity at each pair of gaps, exclusion of its zero cases, and quantitative bounds on the later prime. |
| [PrimeSource.lean](PrimeSource.lean) | Connection to the official one-based prime indexing, including positivity of both rational denominators. |
| [SparseIndices.lean](SparseIndices.lean) and [GlobalCounts.lean](GlobalCounts.lean) | Finite bounds for the number of later primes in dyadic ranges and below dyadic thresholds. |
| [GapCheckSound.lean](GapCheckSound.lean) and [Certified.lean](Certified.lean) | Soundness of the divisor checker, existence of Sun's example, and a closed Lean proof for every later gap of length at most eight, with unrestricted prime indices. |
| [RecordReduction.lean](RecordReduction.lean) | Arithmetic deductions from the three published gap bounds and the short-interval theorem. |

## Rebuild the Lean proofs

The project uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Run the verifier with a prepared checkout of formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
bash verify.sh /path/to/formal-conjectures
```

The verifier checks the Git blob of the registered statement, builds the nine proof modules, and audits the dependencies of 30 theorems. The source snapshot contains the original open conjecture. Each audited theorem is derived independently from the definitions. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a263399.lean)

## Reproduce the finite verification

Run the following command with Python 3 and a C++17 compiler that supports 128-bit integers. Set `--jobs` to the number of search processes to use.

```sh
python3 verify_range.py --jobs 4
```

The script fetches the authors' table of first occurrences, verifies its SHA-256 digest, and checks the gap maxima 1198, 1272 and 1476 on the three prime ranges. For an offline run, pass `--table /path/to/t0.txt.gz`. The gap records are an external computational input. The extension to every later prime when the earlier prime is small uses the corrected short-interval theorem of Cully-Hugill and Lee. [Prime-gap data](https://sweet.ua.pt/tos/gaps.html) · [Corrected short-interval theorem](https://arxiv.org/pdf/2103.05986v3)

The divisor search covers all odd starting primes for $H\le1198$, even when both primes are arbitrarily large. It checks 99,158,350 parameter tuples, finds 3,833,287 integral candidates in the shift range, and leaves the single collision $(11,13,31,37,-9)$. A small sieve checks the case with earlier prime two.

A second implementation enumerates consecutive primes directly. Its run through the upper endpoint $p_{n+1}\le10^9$ checks 50,847,534 primes and finds the same example.

```sh
c++ -O3 -std=c++17 direct_sieve.cpp -o direct_sieve
./direct_sieve 1000000000
```
