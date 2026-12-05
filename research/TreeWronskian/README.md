# A tree Vandermonde coefficient and the sign imbalance of its vertex orders

Let $q=p^a$ with $p$ prime and $a\ge1$. Label the vertices of a rooted tree $T$ by $0,\ldots,2q-1$ so that each parent precedes its children. Give the edge entering $v>0$ a variable $t_v$, and let $S_v$ be the sum of edge variables along the path from the root to $v$, with $S_0=0$.

The following coefficient modulo $p$ is the number of even parent-before-child orders minus the number of odd ones. The sign uses the displayed vertex labels.

$$
H_q(T)=\left[\prod_{v>0}t_v^q\right]\prod_{i<j}(S_j-S_i).
$$

It vanishes modulo $p$ when the tree has no perfect matching. If the tree has a perfect matching $M$, contract each matched edge and let $E(T/M)$ count the parent-before-child orders of the resulting tree. Let $c(M)$ count pairs of matched edges with interleaved endpoints in label order. Then

$$
H_q(T)\equiv (-1)^{c(M)}E(T/M)\pmod p.
$$

For example, a six-vertex tree with parent list $(0,0,0,1,2)$ has matched edges $(0,3),(1,4),(2,5)$ and two orders after contraction. The integer coefficient is $-80$, which agrees with the signed count $-2$ modulo $3$. [Manuscript](TreeWronskian.pdf) · [Lean statements with explicit coefficients, orders and crossing count](CheckedStatements.lean)

## Proof

Removing the edge factors reduces the coefficient to a sum over a finite field. Greene's tree identity expands the remaining product in paths. Each path has grid sum $-1$ after its first vertex is fixed. The polynomial identity in Lean allows repeated field coordinates. [Forest interpolation](GreeneForest.lean) · [Polynomial identity](TreeExpansion.lean) · [Grid sum and sign imbalance](TreeImbalance.lean)

Swap the first consecutive pair in slots $(0,1),(2,3),\ldots$ whose vertices are not adjacent. This cancels orders in opposite-sign pairs. The surviving orders are in bijection with orders of the contracted tree. Two matched edges contribute an odd number of inversions precisely when their endpoints interleave. The bijection and the sign identity hold over the integers. [Cancellation](DominoCancellation.lean) · [Contraction bijection](ContractedOrders.lean) · [Crossing sign](MatchingSign.lean) · [Matching formula](TreeMatching.lean)

## Several prescribed zero degrees

The path case and the question of prescribing a single zero in a monomial derivative walk come from Shah and Kiselev. For several required zero degrees with successive positive spacings $d_1,\ldots,d_s$ summing to $2q-1$, let $N$ be the signed sum of the original falling-factorial weights before Wronskian normalization. The quotient $N/(q!)^{2q-1}$ is an integer. Modulo $p$ it vanishes unless exactly one spacing is odd. In that case it equals the integer multinomial $(q-1)!/\prod_i\lfloor d_i/2\rfloor!$ modulo $p$. The derivation uses a tree made of paths sharing their root. For $q=3$ and spacings $(1,2,2)$, the quotient is $80$, giving the residue $2$. [Shah and Kiselev, §6](https://arxiv.org/abs/2610.35779) · [Manuscript, page 3](TreeWronskian.pdf#page=3)

Lean proves the exact normalization by eliminating one edge variable at a time. It then evaluates the signed orders of the arms as shuffles of increasing blocks. The final theorem takes the spacings in the order in which the derivatives are applied and expresses the residue using ordinary integer factorials. [Leaf extraction](LeafExtraction.lean) · [Weighted derivative walk](PinnedTreeWalk.lean) · [Shuffle count](OrderedBlocks.lean) · [Closed formula](JointPinFormula.lean)

Greene's rational-function identity and the sign-reversing involution on linear extensions are classical ingredients. [Boussicault, Féray, Lascoux and Reiner](https://www-users.cse.umn.edu/~reiner/Papers/Greene.pdf) · [Stanley on sign imbalance](https://arxiv.org/abs/math/0211113) · [Soukup on domino tableaux and quotient orders](https://arxiv.org/abs/2311.02203)

## Reproducing the checks

Use Lean 4.33.1 and a Lake project with mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Run the following commands from this directory. The verifier reads the existing path lemmas from the sibling WronskianValuation directory. It builds the sources in temporary storage, checks the axioms of each public theorem, and replays all 37 proof modules with Lean's kernel. The two-block permutation decomposition is reproduced from the earlier signed-returns proof. Both Python programs use the standard library. [Original block decomposition](https://github.com/i-qedaudit/open-math-agents/blob/36e69f806ebf3c53952473a3e8b897d5f3335024/research/SignedReturns/BlockPermutations.lean)

```sh
bash verify.sh /path/to/formal-conjectures
python3 -B check_tree.py
python3 -B check_weighted.py
```

The first program computes the signed number of vertex orders for all 5,167 increasing trees on 2, 4, 6 or 8 vertices. It separately extracts the integer determinant coefficient in 211 cases, including every increasing tree on four and six vertices. The second program sums the original weights for all 86,356 sets of internal pins at orders 2, 3, 4, 5, 7, 8 and 9. [Tree cross-check](check_tree.py) · [Pinned-walk cross-check](check_weighted.py) · [Lean verifier](verify.sh)
