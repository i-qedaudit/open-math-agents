# Prime-power valuations of the universal Wronskian constants

For every prime $p$, Shah and Kiselev's Wronskian constant $c(p)$ satisfies $v_p(c(p))=p-1$. The authors posed this as Conjecture 5.1 in October 2026. Their November paper established the lower bound and restated the equality as Conjecture 8.6. [October paper](https://arxiv.org/abs/2610.08636) · [November paper](https://arxiv.org/abs/2611.39941) · [OEIS A392714](https://oeis.org/A392714)

More generally, let $q=p^a$ with $a\ge1$, let $E=aq-(q-1)/(p-1)$, and set $\varepsilon_p=(-1)^{p(p+1)/2}$. Then

$$
c(q)\equiv \varepsilon_p^{\,a}p^{E}\pmod{p^{E+1}}.
$$

For instance $v_2(c(4))=5$ and $v_3(c(9))=14$. For odd primes the unit $c(p)/p^{p-1}$ is $-1$ modulo $p$ when $p\equiv1\pmod4$, and $+1$ when $p\equiv3\pmod4$. [Four-page proof](WronskianValuation.pdf)

## What Lean proves

The definition `Wronskian.operatorConstant n` evaluates the signed sum of ordinary nested derivatives of the monomials $1,x,\ldots,x^{2n-1}$ at zero and divides by their Wronskian determinant. This is the monomial specialization in Shah and Kiselev, equation (3) and Lemma 3.2. The letter $n$ denotes the operator order and can be composite. Dzhumadil'daev's theorem identifies the same constant in the universal identity for arbitrary smooth weights. [Original operator theorem](https://arxiv.org/abs/1401.1730) · [Monomial specialization](https://arxiv.org/abs/2611.39941)

The final declarations are `Wronskian.operator_conjecture_8_6`, `Wronskian.operator_prime_power_valuation` and `Wronskian.operator_prime_power_congruence`. The last two apply at every positive prime-power exponent. The proof also establishes integrality at every positive order. [Operator definition and final theorems](WronskianOperators.lean) · [Integrality proof](IntegralNormalization.lean)

The finite-field argument removes adjacent differences from the Vandermonde product on successive partial sums. Across a word of length $2q$ on $q$ field elements, every nonzero evaluation consists of $q$ adjacent equal pairs. Summing their weights by Lagrange interpolation makes the extracted coefficient $1$ in the field. [Paired words](AlternatingWords.lean) · [Path sum](HamiltonPaths.lean) · [Central coefficient](CentralCoefficient.lean)

## Reproducing the checks

The verified environment uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Give the verifier the path to a Lake project with that Mathlib cache. It builds the sources in a temporary directory, treats warnings as errors, checks all theorem axioms and replays the declarations with Lean's kernel. [Verifier](verify.sh)

```sh
bash verify.sh /path/to/formal-conjectures
python3 check_values.py --fetch-oeis
```

The Python check uses the standard library. It computes exact constants by signed nested derivatives through order 11, multiplies the interval polynomials directly through order 4, and checks prime and extension fields independently. The optional OEIS download compares every prime-power index in the published table. Use `--oeis-table PATH` for a saved copy, or omit the option for the offline checks. [Cross-check](check_values.py) · [OEIS table](https://oeis.org/A392714/b392714.txt)
