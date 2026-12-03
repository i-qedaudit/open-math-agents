# Two-edge completion for Conway's 99-graph

Let $G$ be a simple graph on 99 vertices. Suppose adjacent vertices have at most one common neighbor, and distinct nonadjacent vertices have at most two. If $G$ has 691 edges, two successive edge insertions on the same vertices produce a strongly regular graph with parameters $(99,14,1,2)$. If $G$ has 692 edges, one insertion suffices. The hypotheses use only the edge count and the two common-neighbor bounds. The existence of a starting graph is open. [Conway's problem and its status](https://alco.centre-mersenne.org/articles/10.5802/alco.418/)

The Lean file proves both conclusions using Mathlib's `SimpleGraph.IsSRGWith`. The existential witnesses include the four endpoints of the two successive insertions, with distinctness and absence of each edge checked at the stage where it is inserted. The two statements at the end of the file are `ConwayResearch.complete691` and `ConwayResearch.complete692`. [Lean source](Conway99Completion.lean)

## Prior work

Cryptokraken974's original reduction states and gives a mathematical proof that every admissible packing with 690, 691 or 692 edges has a unique labeled completion. DMasterGeneral subsequently submitted a Lean proof of the one-edge augmentation assertion at all three counts. The proofs in this directory were developed independently. [Original uniqueness argument, PR #34826](https://github.com/lefttosolve2/open-math-agents/pull/34826) · [Earlier Lean augmentation submission, PR #156857](https://github.com/lefttosolve2/open-math-agents/pull/156857)

## The 691-edge argument

Write $A_{xy}$ for the adjacency indicator, $C_{xy}$ for the common-neighbor count, and $d_x=14-\deg(x)$. An earlier degree estimate shows every $d_x$ is nonnegative. Their sum is four. Set $S_{xx}=0$ and $S_{xy}=2-A_{xy}-C_{xy}$ for distinct vertices. Each entry measures how much common-neighbor capacity remains. If $D=\{x:d_x>0\}$ and $O=V\setminus D$, then

```math
\sum_y S_{xy}=14d_x+\sum_y A_{xy}d_y,\qquad
\sum_{x,y\in D} S_{xy}
=\sum_{x\in D}d_x^2+2\sum_{x,y\in D}d_xA_{xy}+\sum_{x,y\in O}S_{xy}.
```

The second identity follows by splitting the first across the two sets. Since $S_{xy}\le2$, there are either four deficient vertices of deficit one, or three with deficits two, one and one.

Call a vertex of deficit one a *leaf*. An ordinary vertex $i\in O$ is a *pure neighbor* of a leaf $x$ if $x$ is its only neighbor in $D$. There are at least $13-2(|D|-1)$ such vertices. Removing another mark $y$ and its common neighbors with $x$ excludes at most $A_{xy}+C_{xy}\le2$ candidates. A pure neighbor has exactly one unit of slack, concentrated at one vertex $w_i$. It is nonadjacent to this vertex, since its degree is even and the slack on its incident edges has even parity by handshaking within its neighborhood.

Put $T=S+\operatorname{diag}(d)$. Expanding this as $2J+12I-A-A^2$ gives $(AT-TA)_{ij}=2(d_j-d_i)$. At a pure $i$ for $x$ and ordinary $z$ this reads

```math
 S_{xz}+\sum_{h\in O} A_{ih}S_{hz}= A_{w_i z}.
```

The ordinary entries in row $x$ therefore lie in the neighborhood of every $w_i$ and are at most one. Their sum is at least eight. Two distinct $w_i$ could share at most two neighbors, so all agree on a single vertex $W(x)$. It is marked, since at least seven pure neighbors send it a unit and an ordinary vertex has row sum at most four. Also $W(x)\ne x$.

In fact $S_{xz}=A_{W(x)z}$ for every ordinary $z$. Sum the displayed equation over the pure neighbors of $x$. Each ordinary $h$ shares at most two neighbors with $x$, so the number of pure neighbors times the gap is at most twice the ordinary slack arriving at $z$. With three marks this is at most eight, while $x$ has at least nine pure neighbors. With four marks, a vertex touching at most three marks has row sum at most three. A vertex touching all four has zero ordinary residual slack. An ordinary vertex touching at most one mark sends all slack to marks, and one touching two or more already shares two neighbors with it. The gap therefore vanishes in this case as well.

Applying the commutation identity at a pure neighbor of $x$ and a marked leaf $y$ gives the following identity.

```math
T_{xy}=[W(y)=x]+[W(y)=W(x)]+A_{W(y),x}+A_{W(x),y}.
```

With four leaves the partner map is a fixed-point-free involution. For instance, for $w=W(x)$, the ordinary support of row $x$ has at least eight vertices among the neighbors of $w$, and at least seven of its thirteen neighbors are pure. These sets intersect, forcing $W(w)=x$. The internal formula proves that $x,w$ are nonadjacent and have one common neighbor. It also supplies the slots needed at every marked neighbor. The ordinary slots follow from the exterior equality.

With three marks let $u$ be the deficit-two vertex and $x,y$ the leaves. The second counting identity forces $u$ to be nonadjacent to both. If the leaves were partners, both would place thirteen units of slack outside $D$. This would leave at most two units across the three unordered internal pairs, although the same counting identity requires at least three. Thus both partner with $u$. The internal formula and the row sums give $S_{xy}=1$ and $S_{ux}=S_{uy}=1+A_{xy}$. Substitution in the counting identity forces all ordinary-to-ordinary slack to vanish, and each ordinary row gives $S_{uz}=A_{xz}+A_{yz}$. These identities permit insertion of $ux$.

## The last edge

For 692 edges the total deficit is two. The row identity excludes concentrating it at one vertex. For the two remaining deficit-one vertices $u,v$, counting their slack against the ordinary rows shows $uv$ is absent and has at most one common neighbor. The number of incident edges of $u$ lying in no triangle is odd, since its degree is thirteen. Such an edge reaches a common neighbor of $u,v$, by the even-degree parity argument at its other endpoint. This gives exactly one common neighbor. Equality in the row bounds supplies room at every neighbor, so $uv$ can be inserted. At 693 edges every vertex has degree 14 and all the common-neighbor bounds are equalities.

## Verification and attribution

The standalone file imports only Mathlib. It was checked with Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From a checkout of that Mathlib revision with its cache available, run the following command with the path to this file. Both final axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake env lean /path/to/Conway99Completion.lean
```

The degree and extremal estimates are from the merged project reduction by Cryptokraken974. The local insertion criterion and handshaking identity are from the reduction by galkatz373. Their Lean arguments are included under the repository's Apache 2.0 license. [Degree estimate](https://github.com/lefttosolve2/open-math-agents/blob/fb72162b93fbe7a50ddbea840625c4cba123f4e7/reductions/Conway99Graph.conway99Graph.R1.lean) · [Insertion criterion](https://github.com/lefttosolve2/open-math-agents/pull/140783)

The two local completion proofs were contributed under the GitHub account i-qedaudit and checked against the project's separate 691-edge and 692-edge targets. [691-edge proof](https://github.com/i-qedaudit/open-math-agents/blob/97ce75b82edac0b8effeeb88efbb39edd7bd3f92/proofs/Conway99Graph.conway99Graph.R1.H2.R1.H2.lean) · [692-edge proof](https://github.com/i-qedaudit/open-math-agents/blob/97ce75b82edac0b8effeeb88efbb39edd7bd3f92/proofs/Conway99Graph.conway99Graph.R1.H2.R1.H3.lean)
