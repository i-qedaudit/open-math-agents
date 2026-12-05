# How many plus signs does a decimal integer need?

Every sign budget fails on an explicit decimal integer. If the budget is $m$, put $q=2^m+1$ and put a one in each column $0,q,2q,\ldots,(q-1)q$. This number requires at least $m+1$ signs. More generally, choosing any $q>2^m$ gives a hard input congruent to $q$ modulo nine.

For a uniformly chosen $L$-digit integer, the minimum cost divided by $\log_2 L$ tends to one in probability. The three-page paper derives the limit from a finite counting inequality proved in Lean. Both conjectures in the registered statement about the least hard numbers remain open. [Paper](DecimalCollapse.pdf) · [OEIS A293929](https://oeis.org/A293929)

| Lean file | Result |
| --- | --- |
| [CollapseCover.lean](CollapseCover.lean) | At most $2^m$ short intervals cover all initially occupied columns of an integer that collapses with $m$ signs. |
| [HardNumbers.lean](HardNumbers.lean) | Explicit hard inputs for every budget and residue modulo nine. |
| [BalancedCuts.lean](BalancedCuts.lean) | Midpoint strategy, exact cost of record inputs, and strict increase of A293929. |
| [Counting.lean](Counting.lean) | Upper bound on the number of easy inputs below $10^L$. |
| [RecordBounds.lean](RecordBounds.lean) | Finite density estimate and two-sided bounds on the size of every record. |

## Rebuild

The checked environment uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Run the verifier with the path to a prepared checkout of formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

```sh
bash verify.sh /path/to/formal-conjectures
```

The verifier checks the registered source's Git blob, builds the seven proof modules, and audits the axioms of 18 theorems. The original conjecture is present in the source snapshot. Each result above has its own proof from the definitions. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a293929.lean)
