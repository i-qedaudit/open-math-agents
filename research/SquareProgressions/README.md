# Three squares with the same divisor count

At index 284, the least middle square is **85,100,558,400**. The formula proposed in OEIS A399993 gives **95,406,854,400**. The unique minimizing progression has roots 120120, 291720 and 394680. Each square has 1,701 positive divisors. [Source conjecture](https://oeis.org/A399993) · [Proof and finite certificate](SquareProgressions.pdf)

For every prime `p ≥ 11`, let `e = (p − 1)/2` and `n = (p⁴ + 1)/2`. The least scale in the conjecture is `330ᵉ`. Using the roots `(23, 37, 47) × 210ᵉ` gives a strictly smaller middle square. Along these indices, the conjectured answer exceeds the true minimum by an arbitrarily large factor. [Analytic proof](SquareProgressions.tex) · [Lean proof](InfiniteFamily.lean)

## Formal statements

| File | Result |
| --- | --- |
| [SquareProgressions.lean](SquareProgressions.lean) | Defines the sequence and its conjectured formula using the cardinality of the set of positive divisors. Proves positivity and the proposed upper bound for every positive index. |
| [RootEnumeration.lean](RootEnumeration.lean) | Proves that the bounded search by smallest prime factor covers every possible root. |
| [FirstCounterexample.lean](FirstCounterexample.lean) | Proves the exact auxiliary minimum, the exact least middle square, uniqueness of its progression and the count of 35 eligible roots up to 412,554 at index 284. |
| [InfiniteFamily.lean](InfiniteFamily.lean) | Proves the scale formula, the strict counterexamples and an arbitrarily large multiplicative error at arbitrarily large indices. |

## Reproduction

Run the following from this directory with a Mathlib checkout or a project that imports Mathlib. The checked environment uses Lean 4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and the formal-conjectures checkout `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The script builds the proof modules in a temporary directory and checks the axiom report of every public theorem.

```sh
bash verify.sh /path/to/formal-conjectures
python3 -B crosscheck.py
python3 -B search.py 1201
```

The Python search enumerates multiplicative partitions and all candidate roots within a proven finite bound. It matches the published 50 terms, first finds a strict counterexample at 284 and finds 24 through 1201. A separate direct sieve checks the exact result at 284 and the 66 indices whose full search intervals fit below its cutoff. The Lean results cover the individual index 284 and the infinite theorems. [Search](search.py) · [Independent numerical checks](crosscheck.py) · [Published table](https://oeis.org/A399993/b399993.txt)
