# The generating function of dyadic descent counts

For a rational elliptic curve $E$, let $X_n$ be the number of cosets in $E(\mathbb Q)/2^nE(\mathbb Q)$ times the number of classes in $\operatorname{Sha}(E)[2^n]$. The Lean code uses the groups in the formal-conjectures statement and takes their cardinalities with `Nat.card`.

Two Lean theorems give equivalent formulations of the project step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3`. Each formulation asks for a meromorphic Hasse–Weil continuation of natural order $a$ at 1 for each curve, together with a property of its descent counts.

- In the first formulation, $\sum_{n\ge0} X_n z^n$ diverges at $z=2^{-a}$ and converges at $z=2^{-(a+1)}$.
- In the second formulation, the series near zero sums to $G(z)/(z-2^{-a})$ for an entire function $G$ with $G(2^{-a})\ne0$.

Both equivalences are unconditional. Establishing either comparison for every rational elliptic curve remains the open arithmetic step.

## Proof

Either analytic condition forces some positive-index coefficient to be nonzero. Lean assigns natural cardinality zero to an infinite type. A nonzero coefficient therefore implies that both groups at that level are finite. Divisibility of quotient indices and inclusion of the elements killed by 2 give finiteness at level one. The group-theoretic stabilization theorem of @eoin-or then gives integers $b,N$ such that $X_N>0$ and $X_{n+1}=2^bX_n$ for $n\ge N$. [Assigned step by @carterleffen](https://github.com/lefttosolve2/open-math-agents/blob/690e4e317fb56e8d7f9b13c47fed8f7245b7c1bc/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.lean) · [Stabilization by @eoin-or](https://github.com/lefttosolve2/open-math-agents/blob/690e4e317fb56e8d7f9b13c47fed8f7245b7c1bc/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.lean)

Summing the geometric tail gives

$$
\sum_{n<N}X_nz^n+\frac{X_Nz^N}{1-2^bz}
$$

for $|z|<2^{-b}$. The pole at $p=2^{-b}$ has meromorphic order $-1$ and residue $-X_Np^{N+1}$. Cross-multiplying two entire-numerator representations of the same germ gives an identity of entire functions. Evaluation at a pole shows that their pole locations agree. Either formulation thus identifies $a=b$.

## Lean sources

The modules compile in this order with Lean 4.33.1 and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

1. `DescentSeries.lean` proves the convergence disc and the two dyadic tests.
2. `DescentSeriesPole.lean` constructs the rational continuation and computes its pole order and residue.
3. `DescentSinglePole.lean` proves uniqueness of the pole and obtains a nonzero positive-index coefficient from either analytic condition.
4. `BSDDescentCriterion.lean` proves the two equivalences for the assigned statement.

The final module imports the two project reductions linked above. The four modules compile with automatic implicit variables disabled. All 16 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`.
