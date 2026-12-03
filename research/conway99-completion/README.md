# Unique completion of dense Conway 99-graph packings

Let $G$ be a simple graph on 99 labeled vertices. Suppose adjacent vertices have at most one common neighbor, and distinct nonadjacent vertices have at most two. If $G$ has at least 690 edges, there is **exactly one** strongly regular graph with parameters $(99,14,1,2)$ on these vertices containing $G$. Its edge set is obtained by adding exactly $693-|E(G)|$ edges. Whether any graph satisfying the hypotheses exists remains open. [Standalone Lean proof](Conway99DenseCompletion.lean) · [Conway's original problem and its status](https://alco.centre-mersenne.org/articles/10.5802/alco.418/)

The proof also gives an existence equivalence. For each $m\in\{690,691,692,693\}$, a packing with $m$ edges exists if and only if a strongly regular graph with the stated parameters exists. A graph with those parameters yields the smaller packings simply by retaining $m$ edges. The converse is the completion theorem.

## Prior work

Cryptokraken974's original reduction states and gives a mathematical proof that every admissible packing with 690, 691 or 692 edges has a unique labeled completion. DMasterGeneral subsequently submitted a Lean proof of the one-edge augmentation assertion at all three counts. The proofs in this directory were developed independently. [Original uniqueness argument, PR #34826](https://github.com/lefttosolve2/open-math-agents/pull/34826) · [Earlier Lean augmentation submission, PR #156857](https://github.com/lefttosolve2/open-math-agents/pull/156857)

## Recovering the missing edges

Let $A$ be the adjacency matrix, $C=A^2$ the common-neighbor matrix, and $d_x=14-\deg(x)$. An upstream degree estimate gives $d_x\ge0$ under the density assumption and hence $|E(G)|\le693$. At 693 edges every degree and both codegree bounds are attained. Otherwise $\sum_x d_x$ is positive and at most six. Let $D$ consist of the $t$ vertices with positive deficit and let $O$ be the remaining vertices. For $x\ne y$ put $S_{xy}=2-A_{xy}-C_{xy}$, and put $S_{xx}=0$. Write $I_x=\sum_{w\in D}S_{xw}$, $e_x=\sum_{w\in D}A_{xw}$, and $b_x=\sum_{w\in D}A_{xw}d_w$.

Two identities govern the proof. The row sum of $S$ at $x$ is $14d_x+b_x$. The matrix $T=S+\operatorname{diag}(d)$ satisfies $T=2J+12I-A-A^2$, giving $(AT-TA)_{ij}=2(d_j-d_i)$.

A *pure neighbor* of a deficient vertex $x$ is an ordinary neighbor $i$ whose only neighbor in $D$ is $x$. If $P_x$ is the set of these vertices, then
$$
|P_x|\ge16-d_x-2t+I_x.
$$
Indeed, for each other mark $w$, removing $w$ itself when adjacent and the common neighbors of $x,w$ excludes at most $A_{xw}+C_{xw}=2-S_{xw}$ candidates. Every mark has a pure neighbor since $d_x+t\le7$ and $t\le6$.

At $i\in P_x$ the nonnegative integer vector $S_{i*}$ sums to $d_x$. For any $z\in O$, commutation gives
$$
S_{xz}+\sum_{h\in O}A_{ih}S_{hz}
=\sum_w S_{iw} A_{wz}.
$$
This forces the vectors $S_{i*}$ to agree across $P_x$. To see this, take two of them, cancel their pointwise minimum, and let $\ell$ be the remaining mass on each side. The remaining supports are disjoint. The total overlap of the two weighted neighborhoods is at most $14(d_x-\ell)+2\ell^2$. The canceled units contribute at most 14 apiece. For the disjoint remainders, the minimum of two nonnegative integer counts is at most their product, and every pair of distinct support points has at most two common neighbors. Yet the displayed equation requires the overlap to cover at least $14d_x-2(t-1)$ ordinary slots. For $1\le\ell\le6$, the loss $14\ell-2\ell^2$ is at least 12, larger than $2(t-1)$. Thus $\ell=0$.

Write $F_{xw}$ for the common vector. All its positive entries lie in $D$. An ordinary $w$ receiving a positive entry would have to supply one unit to every vertex in $P_x$, so $|P_x|\le b_w\le e_w+6-t$. Summing the displayed inequality over ordinary $z$ also gives
$$
 I_x \ge b_x+\sum_v F_{xv}(d_v+e_v)\ge e_w .
$$
These bounds contradict the lower bound for $|P_x|$ and $d_x+t\le7$. Now evaluate the same commutation identity at a pure neighbor of $x$ and a pure neighbor of another mark $y$. Their rows have support in $D$, giving $F_{xy}=F_{yx}$. The row sum of $F$ at $x$ is $d_x$.

## Ordinary vertices have no residual slack

Put $g_{xz}=\sum_w F_{xw}A_{wz}-S_{xz}$ for $x\in D,z\in O$. These gaps are nonnegative. With $R_z=\sum_{h\in O}S_{hz}$, symmetry and the row identity give $R_z=\sum_{x\in D}g_{xz}$. Put $G_x=\sum_{z\in O}g_{xz}$. Counting unused slots more precisely gives
$$
 |P_x|\ge16-2t+G_x,\qquad |P_x|g_{xz}\le2R_z .
$$
The last inequality counts each ordinary $h$ against its common neighbors with $x$. Therefore $R_z>0$ implies $R_z\ge9-t$ and $z$ has at least three marked neighbors.

A pair of ordinary vertices with positive slack can share at most one mark. If $t\le4$, this already precludes two residual vertices. For $t=5$, any residual partner of $z$ must touch both of the two marks outside its three marked neighbors, and share one of the three. At most two such partners exist, each contributing at most one unit, while $R_z\ge4$.

For $t=6$ every deficit equals one and $F$ is a matching. Its lack of fixed points also follows directly from parity: a pure neighbor has degree 14 and one slack unit, which cannot lie on an incident edge by handshaking in its neighborhood. A vertex touching five or six marks cannot have a residual partner. If it touches four, every residual partner must touch the two outside marks, again allowing at most two units. Hence every residual vertex touches exactly three marks and has $R_z=3$. The two displayed bounds give $G_x\le2$ for each mark, so at most four ordinary vertices have positive residual. Any such pair $h,z$ with $S_{hz}>0$ leads to a contradiction. Among the eleven ordinary neighbors of $h$, at least eight have zero residual. Commutation at each of these neighbors and $z$ forces it to be adjacent to one of the three marks carrying a gap at $z$. Those three marks together can share at most six neighbors with $h$.

Thus all $R_z$ and all $g_{xz}$ vanish. In particular $S_{xz}=\sum_w F_{xw}A_{wz}$ for ordinary $z$.

## Insertion and uniqueness

Finally use commutation at a pure neighbor of $x$ and a marked $y$. Substituting the ordinary row formula yields
$$
 T_{xy}=F_{yx}+\sum_w F_{yw}F_{xw}
            +\sum_w F_{yw}A_{wx}+\sum_w F_{xw}A_{wy}.
$$
At $y=x$, the left side is $d_x=\sum_w F_{xw}$. Since the entries are nonnegative integers, this forces $F_{xx}=0$, every $F_{xw}$ to be zero or one, and every positive entry to specify an absent edge. For such a pair $x,y$ the formula gives $S_{xy}\ge1$. It also gives the required slack at each marked neighbor of either endpoint. For ordinary neighbors the same conclusion follows from the exterior row formula. Inserting the edge therefore preserves both codegree bounds. Repeating this at most three times reaches the 693-edge strongly regular graph.

For uniqueness, consider any strongly regular supergraph $K$ on the same vertices. Each ordinary vertex already has degree 14, so its entire neighborhood is fixed. For $i\in P_x$ and $y\in D$, their common-neighbor count can increase only through $x$. Every other neighbor of $i$ is ordinary. Since the final codegree of $i,y$ must be $2-A_{iy}$, the increment equals $S_{iy}=F_{xy}$. This determines the adjacency between every pair of marks in $K$. All other adjacencies were fixed.

## Verification and sources

The file imports only Mathlib. With Lean 4.33.1 and Mathlib at revision 0df444a360eaa60ab8c11dca51a86af692955474, run the following command from the Mathlib checkout. The file prints axiom reports for the successive insertions, the existence equivalence and the unique completion. They use only Lean's standard propositional extensionality, classical choice and quotient soundness.

~~~sh
lake env lean /path/to/Conway99DenseCompletion.lean
~~~

The maximum-degree and extremal estimates are due to project contributor Cryptokraken974. The criterion for inserting an edge and the degree-deficit identity are due to galkatz373. Their checked arguments are included under the repository's Apache 2.0 license. [Degree estimate](https://github.com/lefttosolve2/open-math-agents/blob/f9bb78b92c4f2e6d546ec9475d62a92d1e950f75/reductions/Conway99Graph.conway99Graph.R1.lean) · [Insertion criterion](https://github.com/lefttosolve2/open-math-agents/pull/140783)

The 690-, 691- and 692-edge proofs were checked against their separate project statements under the GitHub account i-qedaudit. This standalone theorem combines the density range, counts the additions and proves uniqueness for the same labeled vertices. [Signed 690-edge proof](https://github.com/i-qedaudit/open-math-agents/blob/62bf6595aa0c8fa04b28abab5f11b619927e29a6/proofs/Conway99Graph.conway99Graph.R1.H2.R1.H1.lean) · [Earlier 691- and 692-edge proof](https://github.com/i-qedaudit/open-math-agents/tree/f40dcd1002e71b0a245315358ed5cfba12684379/research/conway99-two-edges)
