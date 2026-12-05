# Recurrent quotients in Cloitre's LCM recurrences

For integers $K\geq0$ and $u\geq1$, start with $X_1=u$ and form

$$
X_n=K X_{n-1}+\operatorname{lcm}(X_{n-1},n),\qquad
Q_n=\frac{X_n}{X_{n-1}}-K,\qquad n\geq2.
$$

**Exactly $1$ and the prime divisors of $K$ occur infinitely often as $Q_n$.** The same answer holds if a fixed integer is only required to divide infinitely many $Q_n$. For $K=0$ this includes every prime. For $K=1$ the only recurring value is $1$. [Four-page proof](LcmRecurrentValues.pdf) · [Checked statements](CheckedStatements.lean)

If $p\mid K$, write $a=\nu_p(u)$ and $h=\nu_p(K+p)$. Then $p\mid Q_n$ exactly at the inputs $n=p^{a+1+jh}$ for integers $j\geq0$, and $Q_n=p$ there. If $p\nmid K$, the proof constructs a reduced residue class of primes that supply $p$ to the sequence. The prime number theorem in that class gives $\nu_p(X_n)\log n\geq\delta n$ for some $\delta>0$ and all sufficiently large $n$. This exceeds the valuation needed to remove $p$ from the quotient. [Exact prime powers](LcmPowerSteps.lean) · [Residue class construction](LcmPrimeSteps.lean) · [Growth estimate](LcmLogGrowth.lean)

## Two trajectories at the same input

Write $X=(K,u)$ and $Y=(J,v)$. For a prime $p$, put $a_X=\nu_p(u)$ and $h_X=\nu_p(K+p)$, with the analogous definitions for $Y$. Let $I_p(X,Y)$ mean that whenever $p$ divides $K$, it also divides $J$, $h_Y$ divides $h_X$, and $a_X\equiv a_Y\bmod h_Y$. The residue comparison is needed only when $p\mid J$.

| Recurring ordered pair | Necessary and sufficient condition |
|---|---|
| $(1,1)$ | Always. For instance, both quotients are $1$ at all sufficiently large powers of $6$. |
| $(p,1)$ | $I_p(X,Y)$ fails. |
| $(1,p)$ | $I_p(Y,X)$ fails. |
| $(p,p)$ | $p$ divides both coefficients and $a_X\equiv a_Y\bmod\gcd(h_X,h_Y)$. |

These are all the recurring pairs. For example, seeds $1$ and coefficients $2,6$ give exactly $(1,1),(1,2),(1,3),(2,1),(2,2)$. The potential sixth pair $(2,3)$ would require the same input to be both a positive power of $2$ and a positive power of $3$. [Joint classification](LcmJointValues.lean) · [Examples](LcmExamples.lean)

Two trajectories agree eventually on divisibility by each fixed integer $d$ exactly when the coefficients have the same prime divisors and, at each such prime, $h_X=h_Y$ and $a_X\equiv a_Y\bmod h_X$. The cutoff may depend on $d$. Coefficients $4$ and $8$ give this agreement for every choice of positive seeds. [Divisibility comparison](LcmTailComparison.lean)

## OEIS indexing and earlier work

In A135508 the coefficient is $2$, the seed is $1$, and $a(i)=Q_{i+1}$ for $i\geq1$. Thus the value $2$ occurs exactly at $i=2\cdot4^j-1$, starting at $1,7,31,127,511$. Lean proves this using the two literal definitions from the pinned Formal Conjectures source. McEachen's conjecture that $a(p-1)=p$ for every prime $p$ with $p-2$ nonprime remains open. [OEIS A135508](https://oeis.org/A135508) · [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/135508.lean) · [Formal connection](LcmRatios.lean)

- Ruiz-Cabello studied varying seeds for coefficient $1$. [2015 paper](https://arxiv.org/abs/1504.05041)
- Cloitre proved exactly which inputs have quotient $2$ for coefficient $2$ and seed $1$. Johnson formalized a theorem that forces the quotient at large primes in specified progressions for those parameters, crediting the earlier modulo-three formalization to @harshshah1618. [Cloitre, Proposition 6.5](https://arxiv.org/html/2510.18891v2#S6.SS3) · [Johnson's proof](https://github.com/alchemist2014/a135508-mceachen-lean)
- Backman proved that each fixed odd prime divides only finitely many quotients for coefficient $2$ and seed $1$. His companion Lean file proves valuation blocks for primes dividing the coefficient with seed $1$. The present proof treats arbitrary coefficients and positive seeds, establishes the growth estimate in Lean and compares two trajectories at the same input. [Backman's paper](https://aixiv.online/abs/2612.01065) · [Valuation blocks](https://github.com/Fink692/cloitre-lcm-recurrence/blob/main/LcmValuation.lean)

## Replay

The proof uses Lean 4.33.1 and mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The analytic library is pinned to its matching revision. With Git, elan, the Lake executable and Python 3 available, run these commands from this research directory. [Prime Number Theorem and…](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5)

```sh
git clone --filter=blob:none https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git
git -C PrimeNumberTheoremAnd checkout 55270df807213fc3584523d09e0311d7dc073ff5
(cd PrimeNumberTheoremAnd && lake exe cache get && lake build PrimeNumberTheoremAnd.Consequences)
python3 -B verify.py PrimeNumberTheoremAnd
python3 -B check_recurrence.py
```

The verifier compiles eleven modules, checks the literal ratio statements, runs `leanchecker` on the research modules and two analytic library modules, and audits the axioms of 44 public results and three imported theorems. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. To check the exact upstream definitions too, supply the pinned `135508.lean` as the second argument to `verify.py`.

The finite check compares 87,912 quotients with the literal integer recurrence and checks the exact prime schedules at 879,912 inputs across 88 trajectories. Passing the OEIS table as a positional argument also compares all 10,000 published indices and values. [McEachen's table](https://oeis.org/A135508/b135508.txt)

The PDF recompiles with two runs of `pdflatex -halt-on-error LcmRecurrentValues.tex`.
