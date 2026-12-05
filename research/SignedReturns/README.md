# Signed permutations by their returns to zero

Consider permutations of distinct real numbers listed initially in increasing order. Keep the permutations whose partial sums are all nonpositive and whose total is zero. Give each its ordinary sign. A return is a positive time at which the partial sum is zero, including the last time for a nonempty permutation.

For example, permute the labels $1,\ldots,6$ and require the sum of the first $k$ labels to be at most $7k/2$ for every $k$. The even count minus the odd count is $1$ for one equality, $-6$ for two equalities and $6$ for three equalities. The total signed count is $1$. [Manuscript](SignedReturns.pdf) · [Lean cardinality formulas](ExactReturns.lean)

## Number of returns

All signed counts vanish unless the set of increments is invariant under negation. For an invariant set of size $n=2q+e$, with $e$ equal to zero or one, let $h=q+e$ and $w=(-1)^{qe}$. The $h$ units are the $q$ opposite pairs and the singleton zero when present. For exactly $r$ returns, the signed count is

$$
w(-1)^{h-r}\,r!\,{h\brace r},\qquad 0\le r\le h.
$$

Here the braces denote a Stirling number of the second kind. The signed count vanishes for $r>h$. The empty permutation contributes $1$ at $r=0$. [Proof](ExactReturns.lean) · [First-return decomposition](FirstReturn.lean)

## Specified return times

Take $0=k_0<\dots<k_\ell=n$ and put $d_i=k_i-k_{i-1}$. Both signed counts below vanish unless the alphabet is invariant under negation and exactly $e$ block lengths are odd. When these conditions hold, the counts are

| Condition on return times | Even count minus odd count |
| --- | --- |
| Every prescribed positive time is a return | $\displaystyle w\,q!/\prod_i\lfloor d_i/2\rfloor!$ |
| The prescribed positive times are exactly the returns | $\displaystyle w(-1)^{h-\ell}\,q!/\prod_i\lfloor d_i/2\rfloor!$ |

Each surviving block consists of opposite pairs and possibly zero. Within a block of $j$ units, requiring a single return introduces a factor $(-1)^{j-1}$. [Required times](MarkedReturns.lean) · [Exact times](ExactCuts.lean) · [Shuffle signs](BlockSigns.lean)

For late-growing permutations of $1,\ldots,n$, a return is an equality in the inequalities $\sum_{i=1}^k\sigma(i)\le k(n+1)/2$. Centering each label $j$ to $2j-(n+1)$ gives the three formulas above for the original even and odd permutation counts. Shah and Kiselev proved the signed count summed over all returns for odd $n$. OEIS A147681 gives the total number of late-growing permutations. [Required equalities in Lean](LateMarked.lean) · [Shah and Kiselev](https://arxiv.org/abs/2610.35779) · [OEIS A147681](https://oeis.org/A147681)

## Reproduce the checks

Run the following commands in this directory. The verifier uses the sibling SignedBallot directory from the same commit. Its optional second argument supplies that directory separately. The checked formal-conjectures revision is 9097e2f90e66d2f6244209cb1c07f7120d17ec53, with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. [Verifier](verify.sh) · [Signed-walk dependency](../SignedBallot/)

~~~sh
bash verify.sh /path/to/formal-conjectures
python3 check_returns.py
~~~

The verifier rebuilds and replays 25 Lean modules and audits the axioms of their 171 public theorems. It separately restates the cardinality formulas using the positive labels, every prefix inequality and the ordinary permutation sign.

The Python check covers every zero-total subset of the integers from $-8$ through $8$ (5,044 subsets). It enumerates permutations of 13 alphabets to test all 680 possible prescribed cut sets, both with extra returns allowed and with the return set exact. A further enumeration tests the original positive-label inequalities on every permutation through size nine. [Independent checker](check_returns.py)
