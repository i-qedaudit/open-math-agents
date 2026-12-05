# Signed permutations with nonpositive partial sums

Let $F(x)$ count the even permutations of a labelled list of real numbers whose partial sums are all nonpositive, minus the number of odd permutations satisfying the same condition. The empty permutation contributes $+1$.

Sort the labels by decreasing absolute value, with the nonpositive entry first at a tie and original label order for equal entries. If the sorted list alternates between nonpositive and positive, beginning nonpositive, then $F(x)$ is the sign of the sorting permutation. Every other list gives $F(x)=0$. This includes lists with repeated values and lists whose total is nonzero. [Proof](SignedBallot.pdf) · [Lean classification](ZeroTotalWalks.lean)

For a strictly increasing list with total zero, a nonzero signed count occurs exactly when the list is symmetric under negation. On a symmetric list of size $2q$ the count is $+1$. At size $2q+1$ it is $(-1)^q$. [Zero-total criterion](ZeroTotalWalks.lean) · [Counts on symmetric lists](SymmetricWalks.lean)

## Late-growing permutations

A permutation of $1,\ldots,m$ is late-growing when the sum of its first $k$ entries is at most $k(m+1)/2$ for every $k$. Let $E_m$ and $O_m$ be its even and odd counts. Centering the labels gives

$$
E_{2q}-O_{2q}=1,\qquad E_{2q+1}-O_{2q+1}=(-1)^q.
$$

At size four, four even permutations and three odd permutations qualify. The total count is odd at every size. Shah and Kiselev proved the odd-size formula in Theorem 2.1 of their paper. The general classification above gives both formulas. [Cardinality proofs in Lean](LateParity.lean) · [Shah and Kiselev](https://arxiv.org/abs/2610.35779) · [OEIS A147681](https://oeis.org/A147681)

## Reproduce the checks

The Lean proof uses the ordinary permutation sign and checks every prefix inequality. The verifier builds nine modules from source, replays them with the Lean kernel, and audits the axioms of all 50 public theorems. Its examples restate the two cardinality theorems using the uncentered positive labels. The checked environment uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. [Verifier](verify.sh) · [Last-entry recurrence](BallotWalks.lean)

```sh
bash verify.sh /path/to/formal-conjectures
python3 check_walks.py
```

The Python check covers all 131,072 subsets of the integer interval from $-8$ to $8$. It also enumerates permutations directly for 1,097 labelled lists and checks the parity formulas through size 16. Passing `--oeis-table PATH` compares all 17 total counts with the published sequence. [Checker](check_walks.py) · [OEIS table](https://oeis.org/A147681/b147681.txt)
