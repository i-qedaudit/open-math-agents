# Binary valuations of central dice coefficients

For a die with faces $0,\ldots,b-1$, write $G_b=1+x+\cdots+x^{b-1}$, and let $s(n)$ count the ones in the binary expansion of $n$. The identity

$$
v_2\!\left([x^{t(b-1)}]G_b^{\,2t}\right)=s(t(b-1))
$$

holds for every integer $t\ge0$ exactly when $b$ is a power of two. Every other positive face count already fails at $t=1$, where the central coefficient equals $b$. The original 16-face case was proved in 2026. The follow-up asks which other geometric lengths have this property. [OEIS A402341](https://oeis.org/A402341) · [Accepted proof by ShadowAlzazel](https://github.com/lefttosolve2/open-math-agents/pull/28421) · [Independent proof and question about other lengths](https://the-omega-institute.github.io/trureturing-mdbook/Problems/oeis-a402341-hussain-central-coefficient-valuation.html)

## Products and sharpness

Let $P=\prod_iG_{b_i}$ for any finite list of power-of-two face counts, including repetitions. Put $L=\sum_i(b_i-1)$, $N=2^r t$ and $D=NL/2$, where $r\ge1$ and $t\ge0$. The central coefficient $C=[x^D]P^N$ is positive and satisfies

$$
v_2(C)=s(D),\qquad C\equiv\binom{2D}{D}\pmod{2^{s(D)+r}}.
$$

Thus the odd parts of the two coefficients agree modulo $2^r$. For every $r\ge2$, taking $P=G_{2^r}$ and $t=1$ makes the valuation of $C-\binom{2D}{D}$ exactly $s(D)+r$. At $r=1$ the product $G_4G_8$ gives $C=108$ and $\binom{20}{10}=184756$, with difference $-2^3\cdot23081$. The proof includes the empty list and exponent zero. [Four-page paper](DyadicDice.pdf) · [Lean statements at the literal coefficients](CheckedStatements.lean)

## Reproduce

Use Lean 4.33.1 with the Mathlib dependencies of formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. With that checkout already built, run the following commands from this directory. The verifier reads the original proof file from the surrounding open-math-agents checkout.

```sh
python3 -B verify.py /path/to/formal-conjectures
python3 -B check_coefficients.py
```

The verifier checks the Git blob of the accepted 16-face proof, extracts its polynomial and binary arithmetic lemmas, and preserves the original credit. It compiles the eight new modules with warnings treated as errors, elaborates the main results again at the literal finite sums, and replays all nine modules with `leanchecker`. It checks the axiom output for every public proof in the new modules and for three upstream lemmas. The Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`.

The independent integer calculation uses polynomial convolution on 896 mixed cases, checks the two-dice criterion for all 128 face counts from 1 through 128, and checks sharpness at orders 1 through 9. For the larger single-die examples it uses inclusion–exclusion on bounded compositions.

| File | Contents |
| --- | --- |
| [DiceGeometry.lean](DiceGeometry.lean) | Factorization of uniform dyadic dice and arbitrary products |
| [DiceDigits.lean](DiceDigits.lean) | Borrowing in binary and the necessity of a power-of-two face count |
| [DiceLifting.lean](DiceLifting.lean) | Divisibility of products and repeated squaring |
| [DiceClassification.lean](DiceClassification.lean) | Classification, exact valuation and higher congruence |
| [DiceFirstOrder.lean](DiceFirstOrder.lean) | First correction under repeated squaring |
| [DiceCarries.lean](DiceCarries.lean) | Binary carries below a fixed power of two |
| [DiceCentralSlice.lean](DiceCentralSlice.lean) | Contribution of the last generator to the central coefficient |
| [DiceOptimal.lean](DiceOptimal.lean) | Sharpness at every order |
