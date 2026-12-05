# Growth of the universal Wronskian constants

For the constants $c(n)$ of OEIS A392714, the coefficient $b$ in Shah and Kiselev's Claim 5.2 is $2\log(2\pi)-1=2.67575413281869\ldots$. They credit O. Zaboronski with the leading order and the bound $b\ge 2.6744$. The full expansion through the linear term is

$$
\log c(n)=2n^2\log n-\bigl(2\log(2\pi)-1\bigr)n^2
       +n\log n+(2-2\log\pi)n+O\bigl(\log^2(n+1)\bigr).
$$

All logarithms are natural, and the formula holds through all positive integers. It determines the first four coefficients in the six-parameter expansion addressed by their Open Problem 1. The coefficients of $\log n$ and the constant term remain open in this calculation. [Four-page proof](WronskianGrowth.pdf) · [Shah and Kiselev, §5.2](https://arxiv.org/abs/2610.08636) · [Second paper, §7.2](https://arxiv.org/abs/2611.39941)

## The finite identity

Write $m=2n-1$, $N=mn$, $h=2n+1$ and $D=\prod_{k=0}^{2n-1}k!$. The adjacent gaps of the grid $x_j=-\cot(j\pi/h)$ give an explicit doubly stochastic matrix $B_n$, with one row per interval and $n$ labelled columns per gap. The exact identities are

$$
c(n)=\frac{n^N\mathcal C_n}{D}\operatorname{per}(B_n),
\qquad
\mathcal C_n=\frac{h^{h/2}}{(2\sin(\pi/h))^{nh}} .
$$

Here $\mathcal C_n$ is the minimum of the product of all interval sums divided by the $n$-th power of the product of the gaps. The permanent has the effective bound

$$
1\le \log\operatorname{per}(B_n)+N\le
  6\pi^2\frac{h}{n}(1+\log N)(1+\log h).
$$

## Verification

Lean proves the exact minimum, the row and column sums, the permanent identity for the original signed differential operator, and the bound on the sum of the maximum entries of the interval rows. The formalization imports the operator definition from the sibling Wronskian valuation project. [Exact capacity](ExactCapacity.lean) · [Cloned columns](ClonedPermanent.lean) · [Operator identity](ScaledIdentity.lean) · [Row maxima](TotalRowMaxima.lean)

The Lean theorem giving the effective error takes the van der Waerden lower bound and the logarithmic rowwise Brégman upper bound as explicit hypotheses. The paper supplies both from the classical permanent theorems and then expands the factorial product using Barnes' formula. This last asymptotic expansion is a manuscript proof. [Effective bound in Lean](PermanentError.lean) · [Van der Waerden bound](https://arxiv.org/abs/0711.3496) · [Brégman–Minc bound](https://doi.org/10.1006/jcta.1996.2727) · [Barnes expansion](https://dlmf.nist.gov/5.17)

The verifier compiles 15 new modules and 17 source dependencies with warnings as errors. It checks the axioms of all 104 new public theorems and replays the compiled modules with the kernel. The verified environment uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, supply a cached Lake project using that revision. [Verifier](verify.sh)

```sh
bash verify.sh /path/to/formal-conjectures
python3 check_growth.py --fetch-oeis
```

The Python program uses exact integer permanents through order three, checks the balancing and capacity formulas directly through sample order 100, and compares the finite bounds with the published table. It also accepts `--oeis-table PATH` or runs offline on five known values. [Numerical checks](check_growth.py) · [OEIS table](https://oeis.org/A392714/b392714.txt)
