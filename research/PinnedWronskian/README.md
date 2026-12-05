# Pinned Wronskian sums

Shah and Kiselev asked what happens to the signed expansion of the Wronskian constant $c(p)$ when the degree after the $k$th derivative is required to be zero. Their Proposition 6.1 verified a pattern for $2\le p\le14$. Conjecture 6.2 proposes that it continues at every order. [Original paper, §6 and Table 4](https://arxiv.org/pdf/2610.35779#page=15) · [OEIS A392714](https://oeis.org/A392714)

For every $p\ge1$ and $0\le k\le2p-1$, the normalized sum is

$$
(-1)^{kp+\binom{k+1}{2}}c(p).
$$

At even $p$ the signs beginning at $k=1$ are $-,-,+,+$. At odd $p$ they are $+,-,-,+$. Each pattern repeats every four steps. Both endpoints give $+c(p)$. For example, at $p=2$ the four sums including the endpoints are $2,-2,-2,2$. [Two-page proof](PinnedWronskian.pdf) · [TeX source](PinnedWronskian.tex)

The proof uses one variable for each derivative. Selecting a term that returns to degree zero makes the Vandermonde determinant depend on two walks starting at the same point. Reversing the first walk joins them into a single walk. Reversing its vertices gives the determinant sign, and negating its increments gives the remaining sign in the formula. [Vandermonde identity](PinnedCoefficient.lean) · [Selection of the pinned permutations](PinSelection.lean)

## The Lean theorem

The theorem `signed_pinned_sum` uses the inequalities defining the contributing permutations, the equation for the pin, the original falling factorial weights, and the Wronskian normalization $\prod_{j=0}^{2p-1}j!$. Lean also proves equality before division, the equivalence with nested differentiation, and both sign periods. [Signed sum](FallingWeights.lean) · [Admissible paths](PinnedPaths.lean) · [Integer identity](PinnedTheorem.lean) · [Sign periods](PinSigns.lean)

## Reproduce the checks

The verifier uses Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. It builds this proof and its sibling Wronskian valuation modules in a fresh directory, replays them with the Lean kernel, and audits the axioms of every public theorem. The verifier also checks the theorem with the permutation filter written out. [Verifier](verify.sh) · [Operator definitions](../WronskianValuation/WronskianOperators.lean)

```sh
bash verify.sh /path/to/formal-conjectures
python3 check_pins.py
```

The Python check enumerates the permutations directly through order 4 and computes all 90 pinned sums through order 9 by grouping partial walks with the same set of exponents. Supply `--oeis-table PATH` to compare the unpinned sums with the published values. [Numerical check](check_pins.py) · [OEIS table](https://oeis.org/A392714/b392714.txt)
