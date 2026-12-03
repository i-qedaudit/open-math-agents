# Monochromatic progressions and the lower variant of Erdős 142

For fixed $k\ge3$ and $r\ge0$, every coloring of $[1,N]$ with $(\lceil\log N\rceil+1)^r$ colors has a monochromatic nonconstant $k$-term arithmetic progression for all sufficiently large $N$. The common difference is positive, and all $k$ terms lie in $[1,N]$ and have the color of the starting point. The assigned step is $k\ge4$, $r=4$. [Unconditional Lean theorems](Erdos142ExternalResult.lean) · [Exact project step](https://github.com/lefttosolve2/open-math-agents/blob/af5ef36fd7d149f0543eb27a257368098b484940/reductions/Erdos142.erdos_142.variants.lower.R1.H2.R2.lean)

There are two further conclusions.

* The external extremal number equals the original Formal Conjectures function $r_k(N)$ for every $k\ge2$ and every $N$. For $k\ge3$, $r_k(N)=o(N/(\log N)^p)$ for every fixed natural $p$. The elementary length-two case gives the parent lower variant $r_k(N)=o(N/\log N)$ for every $k\ge2$. The asymptotic formula for $r_k$ in the main question remains open. [Definition comparison and lower variant](Erdos142ExtremalBridge.lean) · [Original statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean#L45)
* One can choose pairwise disjoint monochromatic progressions of length $k$ covering all but fewer than $N/(\lceil\log N\rceil+1)^p$ points, for any prescribed natural $p$ and all sufficiently large $N$. There is also a finite bound. On any subset of $[1,N]$, a packing leaves at most $q\,r_k(N)$ points uncovered when $q$ colors are available and $k\ge2$. [Packing theorem](Erdos142Packing.lean)

## Published input and deduction

OpenAI's *Quasipolynomial Bounds for Arithmetic Progressions* supplies the quantitative density theorem. Its public Lean development exports the intermediate density bound directly as well as the reciprocal-sum conclusion. The paper also expressly gives a sufficient van der Waerden threshold in the number of colors. This package specializes the published result. The project reduction already cited the paper's coloring inequality. [Published density theorem in Lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L35) · [Coloring thresholds in the paper, §1.4](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/build/sections/00-introduction.tex#L294)

For fixed $k\ge3$ there are positive constants $C,c,\eta$ for which the maximum size of a progression-free subset of $[1,N]$ is at most $CN\exp(-c(\log\log N)^{1+\eta})$ for $N\ge3$. The exponential factor is eventually smaller than any given negative power of $\log N$. If $q$ times the extremal size is less than $N$, at least one color class contains a progression. The finite theorem retains the sufficient inequality $qC\exp(-c(\log\log N)^{1+\eta})<1$. The two analytic tail lemmas follow OpenAI's proof, under its Apache 2.0 license. [Coloring deduction](Erdos142ColorArgument.lean) · [Original analytic lemmas](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Estimates/UniformRelativePatchSource.lean#L18) · [Original finite coloring argument](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Basic.lean#L84)

For the packing bound, remove a monochromatic progression whenever more than $q\,r_k(N)$ points remain. At each removal the largest remaining color class has more than $r_k(N)$ points, and the remainder decreases strictly. The logarithmic estimate applied with exponent $p+r$ yields the asserted coverage. To identify the extremal numbers the proof translates between a progression as a finite set of cardinality $k$ and one specified by its first term and a positive common difference. The restriction $k\ge2$ ensures a zero-difference progression cannot have $k$ distinct points. The length-two asymptotic argument follows the earlier project reduction. [Formal Conjectures definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean) · [Earlier project reduction](https://github.com/lefttosolve2/open-math-agents/blob/af5ef36fd7d149f0543eb27a257368098b484940/reductions/Erdos142.erdos_142.variants.lower.R1.lean)

## Reproducing the checks

The unconditional file uses OpenAI's pinned Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The complete transitive closure of the density theorem contains 4,136 OpenAI Lean modules. To compile the package in the upstream environment, check out openai/math at 3344da59991ed94f9ba711217b29c1d760badfa6 and use the commands below from its lean directory. Set the first variable to this directory of proof sources. [Upstream Lake configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lakefile.lean)

~~~bash
proof_dir=/absolute/path/to/research/erdos142-progressions
proof_build=$(mktemp -d)
ap=FormalConjecturesForMathlib/Combinatorics/AP/Basic
mkdir -p "$proof_build/$(dirname "$ap")"
curl -fsSL "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/9097e2f90e66d2f6244209cb1c07f7120d17ec53/$ap.lean" \
  -o "$proof_build/$ap.lean"
cp "$proof_dir"/Erdos142{ColorArgument,Packing,ExtremalBridge,ExternalResult}.lean "$proof_build/"
lake exe cache get
lake build +OAI.Combinatorics.Progressions.Results.Conclusions
lake env bash -s -- "$proof_build" "$ap" <<'SH'
set -eu
proof_build=$1
export LEAN_PATH="$proof_build:$LEAN_PATH"
for module in "$2" Erdos142ColorArgument Erdos142Packing Erdos142ExtremalBridge Erdos142ExternalResult
do
  lean -DautoImplicit=false --root="$proof_build" -o "$proof_build/$module.olean" "$proof_build/$module.lean"
done
SH
~~~

On the project's Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, the desk bridge takes the published density theorem as an explicit hypothesis. Its two conclusions refer to the actual staged coloring step and the type of the original lower variant. The external proof above supplies the hypothesis on its own toolchain. The project-side bridge also uses unchanged copies of OpenAI's Model and Results.Basic modules. [Desk bridge](Erdos142DeskBridge.lean)
