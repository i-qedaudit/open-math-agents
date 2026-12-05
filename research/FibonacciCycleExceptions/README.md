# Repeated eigenvalues of Fibonacci-weighted cycles

Take the first `n` letters of the infinite Fibonacci word starting `ABAABABA`, with edge weights 1 for A and 2 for B. Let `a(n)` count the distinct eigenvalues of the resulting cycle's weighted Laplacian. Scott Foltz's question asks at which lengths the spectrum has repetitions. The earlier formal proof determines every value through 400 and proves `a(4 F_k) = 3 F_k` for every Fibonacci index `k ≥ 4`. [OEIS A401899](https://oeis.org/A401899) · [Earlier proof](https://github.com/lefttosolve2/open-math-agents/pull/118077)

## Results

- At every length `n ≥ 3`, the equality `a(n) = n − 1` holds exactly at 33, 53 and 106. [Proof](CycleClassification.lean)
- A rational eigenvalue has multiplicity two exactly at the following five pairs of length and eigenvalue. They are `(20, 1)`, `(32, 2)`, `(33, 1)`, `(53, 1)` and `(106, 1)`. [Proof](CycleClassification.lean)
- For every Fibonacci index `k ≥ 4`, all eigenvalues are simple at lengths `F_k`, `2 F_k` and `3 F_k`. Together with the earlier result at `4 F_k`, this determines the first four multiples of every such Fibonacci number. [Proof](CycleFirstMultiples.lean)
- Between 401 and 8,000 inclusive, every eigenvalue is simple except at lengths 576, 932, 1,508, 2,440, 3,948 and 6,388. Each of these six lengths has precisely `3n/4` distinct eigenvalues. [Proof](CycleThrough8000.lean)

Any further exceptional length outside the four-times-Fibonacci family must exceed 8,000 and have at least two distinct repeated irrational eigenvalues. Whether such a length exists remains open. [Paper](FibonacciCycleExceptions.pdf) · [Exact Lean statements for the original matrix](CheckedStatements.lean)

## Reproduction

Use a checkout of `google-deepmind/formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache installed. This pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run

```sh
python3 -B verify.py /path/to/formal-conjectures
python3 -B check_spectrum.py
```

The verifier reads the upstream cycle statement and proof from the surrounding open-math-agents checkout. An optional second argument to `verify.py` selects that checkout explicitly. Both files are verified against pinned Git blob hashes. The importer retains the original problem as a proposition and compiles the accepted proof of it alongside its spectral lemmas. The verifier compiles all modules in a fresh directory, checks the four displayed claims against the original matrix, audits the public theorems' axioms, and replays every module with `leanchecker`. [Importer](import_source.py) · [Verifier](verify.py)

The separate standard-library Python check computes characteristic polynomials and their gcds with their derivatives at every length from 3 through 120. It also evaluates the long-range certificate at 769, where its largest gcd is 769. Lean uses a separate evaluation at 1009. [Exact arithmetic check](check_spectrum.py)
