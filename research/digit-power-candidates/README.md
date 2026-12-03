# How many powers can pass the first two tests for OEIS A113010?

For a positive integer $n$, let $D(n)$ and $S(n)$ be its decimal length and digit sum. A fixed point satisfies $n=D(n)^{S(n)}$. The question asks whether any fixed point besides 1 and 32 exists. Write $d=D(n)$ and $s=S(n)$. This note counts digit lengths for which some power survives the two necessary conditions

$$D(d^s)=d,\qquad d^s\equiv s\pmod 9.$$

Write $C(X)$ for the number of such lengths between 10 and $X$, inclusive. Then

$$C(X)=\frac{\log 10}{9}\sum_{10\le d\le X}\frac1{\log d}+O(X^{2/3})
       \sim \frac{X}{9\log_{10}X}.$$

Here and below, $\log$ is the natural logarithm. For every fixed positive decimal prefix $P$, the proportion of these candidate powers beginning with $P$ tends to $\log_{10}(1+1/P)$. For every fixed positive integer $k$, the proportion ending in at least $k$ zeros tends to $1/10$. Both conditions together have limiting proportion $\log_{10}(1+1/P)/10$. The original fixed-point question remains open. [OEIS A113010](https://oeis.org/A113010) · [Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/OEIS/113010.lean)

## Counting the admissible powers

The identity $n\equiv S(n)\pmod9$ gives the residue condition. For $d\ge10$ the length condition is precisely

$$F_1(d)\le s <F_0(d),\qquad F_c(x)=\frac{(x-c)\log 10}{\log x}.$$

The interval has width at most one. Its lower endpoint exceeds one, so each length contributes at most one integer exponent and the exponent is at least two. For such exponents the last congruence depends only on $a=d\bmod9$ and $r=s\bmod18$, since $a^{t+18}\equiv a^t\pmod9$ for $t\ge2$. Every base class admits exactly two exponent classes.

| $a$ | Permitted $r$ |
| ---: | --- |
| 0 | 0, 9 |
| 1 | 1, 10 |
| 2 | 5, 16 |
| 3 | 0, 9 |
| 4 | 4, 13 |
| 5 | 4, 11 |
| 6 | 0, 9 |
| 7 | 7, 16 |
| 8 | 10, 17 |

For a permitted pair $(a,r)$ and $d\equiv a\pmod9$, put $v_c=(F_c(d)-r)/18$. The number of exponents in that class is exactly $\lceil v_0\rceil-\lceil v_1\rceil$. Write $E(t)=\lceil t\rceil-t=\{-t\}$, including $E(t)=0$ at integers. The count splits into $(F_0-F_1)/18$ and $E(v_0)-E(v_1)$. Summing the first part gives precisely the displayed main term since there are two exponent classes at each length. The remaining terms are sums of $E(v_c)-1/2$ along the corresponding arithmetic progression. There are 18 residue pairs and two endpoints.

## Bounding the endpoint sums

For $0\le c\le1$, differentiating twice gives

$$-F_c''(x)=\frac{\log 10}{x(\log x)^3}
       \left(\log x-2+\frac{c}{x}(\log x+2)\right).$$

When $\log x\ge4$, this lies between $(\log 10)/(2x(\log x)^2)$ and $(2\log 10)/(x(\log x)^2)$. On a block $Y\le d<2Y$, write $d=a+Mj$ with fixed modulus $M$. For the phase $h(F_c(a+Mj)-r)/18$, the second derivative in $j$ therefore has absolute value between fixed positive multiples of $h/(Y(\log Y)^2)$. For the full count $M=9$. The same bound holds for the negative phase. The van der Corput second-derivative estimate bounds the absolute exponential sum by a constant times

$$\frac{\sqrt{Yh}}{\log Y}+\frac{\sqrt Y\log Y}{\sqrt h}.$$

This bound also covers a shortened block because its number of terms is at most $Y+1$. [Graham and Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf#page=8)

For $H=\lfloor Y^{1/3}\rfloor$, the unnormalized Erdős–Turán discrepancy bound is a constant times the block length divided by $H+1$, plus the sum of the above bounds divided by $h$ for $1\le h\le H$. Its three terms are $O(Y/H)$, $O(\sqrt{YH}/\log Y)$ and $O(\sqrt Y\log Y)$, hence together $O(Y^{2/3})$. The centered fractional-part sum is bounded by this discrepancy. Indeed, for $z\in[0,1)$ the integral of $\mathbf{1}_{[u,1)}(z)$ over $0\le u\le1$ is $z$, while the integral of $1-u$ is $1/2$. Apply this identity to $z=\{-v_c\}$. Summing over dyadic blocks gives $O(X^{2/3})$ for each of the finitely many centered endpoint sums. The stated asymptotic follows by integral comparison for $\sum 1/\log d$. [Erdős–Turán discrepancy inequality, Lemma 2.7](https://doi.org/10.1112/jlms.70519)

## Leading digits and trailing zeros

If $P$ has $m$ digits, the powers beginning with $P$ satisfy $P10^{d-m}\le d^s <(P+1)10^{d-m}$ for $d\ge m$. The new endpoints are $F_c$ with $c=m-\log_{10}P$ and $c=m-\log_{10}(P+1)$. Both offsets lie in $[0,1]$. Their width is $\log(1+1/P)/\log d$, so the derivative estimate applies unchanged and gives the asserted proportion.

For $s\ge k\ge1$, the last $k$ digits are zero exactly when $10\mid d$. Indeed, divisibility by $2$ and $5$ passes from $d^s$ to $d$, and $10\mid d$ supplies at least $s$ trailing zeros. The lower endpoint $F_1(d)$ tends to infinity, so removing exponents $s<k$ costs only finitely many lengths. Use modulus $M=90$ to impose $10\mid d$ along with the previous residue condition. Each of the nine base classes modulo nine has exactly one lift modulo 90 divisible by ten. Among these multiples the main term is one tenth of the unrestricted main term, up to $O(1)$, by grouping the decreasing weights $1/\log d$ in consecutive blocks of ten. The same proof with the prefix endpoints gives the joint proportion.

## What Lean verifies

The Lean modules derive the necessary conditions from the project definition, check the full residue table, prove both endpoint inequalities, and count each length once. They also verify the derivatives and their two-sided bounds, the exact identity for the counting error, and the factor 36 transferring a common endpoint error bound to $C(X)$. They prove the prefix test and the divisibility characterization of trailing zeros. The exponential-sum estimate, discrepancy inequality and resulting asymptotic are the written argument above and use the cited analytic theorems.

Earlier work on the desk proved zero density for fixed-point lengths and bounded gaps between lengths passing the two tests. The present count gives the leading constant and the distribution of significant digits among the survivors. Desk notes 1083240 and 907185 give those earlier results. [Project notes](https://lefttosolve.com/p/OeisA113010.conjecture)

## Reproduce the checks

After project setup, from the repository root run

~~~sh
bash research/digit-power-candidates/verify.sh
~~~

With the GMP and MPFR development libraries installed, from this directory run

~~~sh
g++ -std=c++17 -O2 scan.cpp -lmpfr -lgmp -o /tmp/a113010-scan
/tmp/a113010-scan 10000000 > /tmp/a113010-measurements.jsonl
diff -u measurements.jsonl /tmp/a113010-measurements.jsonl
python3 check_small.py /tmp/a113010-measurements.jsonl
~~~

The scan uses 96-bit outward-rounded intervals for every logarithmic comparison. When an interval touches a leading-digit boundary, it can compute the integer power directly. The independent Python check uses integer powers for every length through 1,000. At ten million, 1,531,028 lengths passed the length test and 170,803 also passed the congruence. Of those, 50,821 began with the digit 1. These are counts of the two necessary conditions. Checking the full digit-sum equality is a separate computation.
