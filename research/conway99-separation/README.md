# The sharp common-edge bound for labeled Conway 99-graphs

Two distinct strongly regular graphs with parameters $(99,14,1,2)$ on the same 99 labeled vertices share **at most 669 edges**. Consequently, any graph on those vertices with at least **670 edges** has at most one such completion. If even one Conway graph exists, the bounds are sharp. Swapping any two of its labels gives a different Conway graph sharing exactly 669 edges. Their intersection has two distinct completions. [Standalone Lean proof](Conway99Distance.lean)

Every pair sharing 669 edges arises in this way. The transposed labels are exactly the two vertices that lose more than one edge, and each loses twelve. Thus a Conway graph, if one exists, has **exactly 4,851** other labeled Conway graphs at this minimum distance, one per unordered pair of labels. Every 669-edge graph has **at most two** completions. The transposition intersections have exactly two. [Classification and exact counts in Lean](Conway99Extremizers.lean)

The label set matters. The two graphs realizing sharpness are isomorphic by the transposition. Existence of a graph with these parameters is Conway's original problem. The earlier 690-edge theorem also gives existence of a completion under codegree caps. That result has an earlier public mathematical argument by Cryptokraken974 and Lean augmentation work by DMasterGeneral. The 670-edge statement concerns uniqueness and assumes neither codegree caps on the input nor existence of a completion. [Conway problem background](https://alco.centre-mersenne.org/articles/10.5802/alco.418/) · [Earlier 690-edge argument](https://github.com/lefttosolve2/open-math-agents/pull/34826) · [Earlier Lean augmentation](https://github.com/lefttosolve2/open-math-agents/pull/156857) · [690-edge completion and further attribution](https://github.com/i-qedaudit/open-math-agents/tree/3be4657d3d2d2be637717740e83d902157ac93f6/research/conway99-completion)

## Why two completions must lose at least 24 edges

Write $G,H$ for two different completions, $s=|E(G)\setminus E(H)|$, and $D$ for the set of vertices whose rows change. Write $t=|D|$. At vertex $y$ let $a_y$ be the number of lost neighbors. Regularity gives the same number of gained neighbors and $\sum_{y\in D}a_y=2s$.

For fixed $y$, write $X,Y$ for the sets of lost and gained neighbors. For $i$ outside $D$, the number of neighbors of $i$ in $X$ equals its number in $Y$. Indeed the two graphs agree on the row at $i$, and the common-neighbor count of $i,y$ is fixed by their adjacency. Distinct vertices of $G$ have at most two common neighbors. Thus the unions of the neighborhoods of $X$ and $Y$ each have size at least $14a_y-a_y(a_y-1)$, while their intersection has size at most $2a_y^2$. Their symmetric difference lies in $D$. This proves $t\ge30a_y-6a_y^2$. The Lean proof obtains the same bound directly by summing the first two moments of the incidence counts.

Suppose $s\le23$, so $t\le46$. If all $a_y\ge2$, then $t\le23$. The preceding bound rules out $a_y=2,3,4$. Now all $a_y\ge5$, and some changed vertex has at least ten distinct changed neighbors, giving $t\ge11$ and $2s\ge55$. Hence some $y$ loses a single neighbor $x$ and gains a single neighbor $z$. Both $x,z$ lie in $D$. Outside $D$ their rows in $G$ coincide. Outside $x,z$ these rows differ at **exactly 24** vertices, by degree 14 and the two possible common-neighbor counts. Thus $t\ge26$.

Let $R$ consist of the vertices in $D$ having at least twelve neighbors in $D$. Each lost neighbor $x$ of a vertex with $a_y=1$ belongs to $R$. All neighbors of $x$ outside $D$ also neighbor its partner $z$, so there are at most two. Writing $\ell$ for the number of vertices with $a_y=1$ and $r=|R|$, we obtain $\sum_{x\in R}a_x\ge\ell$ by counting the corresponding lost incidences. Outside $R$, each changed vertex contributes at least two except for at most $\ell$ vertices that contribute one. Adding yields $t\le s+r$.

For any $m$ vertices of $R$, write $b_i$ for the number adjacent to $i$. Over $i\in D$ we have $\sum b_i\ge12m$ and $\sum\binom{b_i}{2}\le2\binom{m}{2}$. At $m=9$, the integer bound $\binom b2\ge2b-3$ and $t\le46$ contradict these inequalities. Hence $r\le8$ and $t\le31$. Four vertices of $R$ would cover at least $48-2\binom42=36$ vertices in $D$, so $r\le3$ and $t\le26$. Three would cover at least $36-2\binom32=30$, leaving $r\le2$ and $t\le25$. This contradicts $t\ge26$.

Therefore $s\ge24$. Each Conway graph has 693 edges, giving the maximum overlap of 669. For sharpness, transpose $x,z$. Each of the 24 other vertices adjacent to exactly one of them loses one edge, and every other edge of the original graph is retained.

## When the overlap is 669

At $s=24$ we still have a vertex losing just one neighbor. Otherwise $t\le24$, the bound $t\ge30a_y-6a_y^2$ rules out lost degrees two and three, and every changed vertex loses at least four neighbors. Then $t\le12$, ruling out lost degree four as well. Five lost neighbors at every changed vertex would force both $t\le9$ by the total degree and $t\ge11$ by the distinct lost and gained neighbors.

The two partners of a vertex losing one neighbor again give $t\ge26$. At first $t\le48$. Ten vertices of $R$ would give $\sum_{i\in D} b_i\ge120$ and $\sum_{i\in D}\binom{b_i}{2}\le90$. The inequality $\binom b2\ge2b-3$ would give at least 96. Thus $r\le9$ and $t\le33$. The four- and three-vertex bounds then give $r\le2$ and $t\le26$. Consequently $t=26$, $r=2$, and the budget $t\le s+r$ is attained.

Every changed vertex outside $R$ loses at most two neighbors. Otherwise its extra unit would make the budget strict. The bound for lost degree two would require $t\ge36$, so each of the 24 vertices outside $R$ that changes loses exactly one neighbor and gains exactly one. Both of these partners belong to $R$. This interchanges the columns of the two vertices in $R$ on every such row. The other rows outside $R$ already agree on these columns. Regularity now forces the remaining adjacency between the two vertices of $R$ as well. Each loses twelve neighbors since the 24 one-edge losses leave 24 units of lost degree for the two vertices of $R$, each of which can lose at most twelve among 26 changed vertices.

For a 669-edge graph $B$ with two completions $G,H$, their intersection must equal $B$. Once $G$ and $B$ are fixed, the lost edges $E(G)\setminus E(B)$ identify the two transposed vertices by their lost degrees. Their interchange determines $H$. Conversely, a transposition gives the prescribed pair of exceptional vertices. This bijection counts $\binom{99}{2}=4851$ nearest labeled graphs.

## Checking the proof

Use Lean 4.33.1 with Mathlib at commit 0df444a360eaa60ab8c11dca51a86af692955474. The distance file imports only Mathlib, and the classification file imports the distance file. From the Mathlib environment, pass the absolute directory containing the two sources to the following commands. The two files print seventeen axiom reports across the lower bound, equality cases, uniqueness, bijection and exact counts. [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

~~~bash
proof_dir=/absolute/path/to/research/conway99-separation
lake env bash -s -- "$proof_dir" <<'SH'
set -eu
proof_dir=$1
export LEAN_PATH="$proof_dir:$LEAN_PATH"
for module in Conway99Distance Conway99Extremizers
do
  lean --root="$proof_dir" -o "$proof_dir/$module.olean" "$proof_dir/$module.lean"
done
SH
~~~
