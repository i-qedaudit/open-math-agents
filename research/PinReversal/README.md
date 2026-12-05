# Exact cancellation for prescribed zero degrees

Fix any derivative order $q\ge1$. In the signed monomial sum of Shah and Kiselev, require degree zero at the cumulative sums of positive spacings $d_1,\ldots,d_s$ with total $2q-1$. If the number of odd spacings is $3$ modulo $4$, **the signed integer sum is zero**. Its tree Vandermonde coefficient is zero as well. For example, at order $6$ with spacings $(1,3,7)$, admissible words occur and their signed weights cancel. [Manuscript](PinReversal.pdf) · [Original derivative problem, §6](https://arxiv.org/abs/2610.35779) · [Lean statements](CheckedStatements.lean)

Reverse each block in place and complement every degree label $e$ to $2q-e$. Each closed block visits its heights in reverse. The derivative weight at a step depends only on the height reached, so the product of weights is preserved. The sign changes by $(-1)^{\binom{o}{2}}$, where $o$ counts the odd spacings. The proof applies to all orders, including products of distinct primes. [Height reversal](ReverseWalk.lean) · [Block signs](ReverseBlocks.lean) · [Signed sum](ExactReversal.lean)

The theorem `reading_sum_zero` uses spacings in the order in which the derivatives are applied, the signed permutation sum, and the falling-factorial walk from the tree development. Lean also checks that its numerical coefficient vanishes over the integers. [Walk with marked steps](MarkedSteps.lean) · [Original sum and tree coefficient](PinnedExact.lean) · [Companion tree proof](https://github.com/i-qedaudit/open-math-agents/tree/fc3969068b5727e44d22de3767d0ef2bca708c7e/research/TreeWronskian)

## Reproducing the checks

Use Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory run the following commands. The verifier rebuilds the Lean dependencies from the sibling TreeWronskian and WronskianValuation directories, replays the five exact-cancellation modules with the kernel, and checks every public theorem's axioms.

```sh
python3 verify.py /path/to/formal-conjectures
python3 -B check_reversal.py
```

The numerical check evaluates the signed integer sums for all 87,381 sets of required cuts at orders 1 through 9. It checks exact zero in every one of the 43,648 cases covered by the theorem. A second check enumerates 17,502 short words and starting heights and verifies the forward and reverse weights whenever the word is admissible. [Numerical check](check_reversal.py) · [Lean verifier](verify.py)
