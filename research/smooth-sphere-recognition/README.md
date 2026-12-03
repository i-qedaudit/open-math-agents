# Recognizing the smooth structure on a homotopy sphere

Let $M$ be a Hausdorff smooth $n$-manifold homotopy equivalent to the standard sphere $S^n$. For every $n\ge 2$ the following conditions are equivalent.

1. $M$ is diffeomorphic to $S^n$.
2. There is a smooth map $f:S^n\to M$ whose derivative is invertible at every point.
3. There is a proper smooth map $g:M\to S^n$ whose derivative is invertible at every point.

The source of the map in (2) is compact. The theorem allows $M$ to have an arbitrary universe and assumes neither compactness nor second countability of $M$. In dimension one, (2) gives an equivalence if the induced map on fundamental groups is surjective at one base point. For a map of circles this additional condition picks out winding number $+1$ or $-1$.

This gives an exact reformulation of the desk's smooth Poincaré assignment in dimensions $1,2,3,5,6,12,56,61$. In the last seven dimensions the only construction still needed is a smooth map from $S^n$ to the given homotopy sphere with invertible derivative everywhere. In dimension one the map must also pass the fundamental-group test. The classification itself remains to be formalized.

## Proof

Fix $n\ge 2$. The standard sphere is simply connected, and a homotopy equivalence transfers simple connectivity to $M$. In charts, an invertible derivative gives a local smooth inverse by the Banach inverse function theorem. The proof shrinks an open neighborhood until the derivatives remain invertible and the inverse is smooth throughout the image. Thus a map as in (2) is a local diffeomorphism. Its compact source and Hausdorff target make it a covering.

A connected covering of a simply connected, locally path-connected space is one-sheeted. Lift the identity map of the base, fixing a chosen point upstairs. This gives a section. Its composite with the projection and the upstairs identity are lifts that agree at the chosen point, so the two maps agree throughout the connected total space. The covering is bijective, and its smooth local inverses give a global diffeomorphism.

For (3), properness makes the map closed and each fiber compact. A local homeomorphism has discrete fibers, so these compact fibers are finite. The closed map with these local charts is a covering, and the same argument applies. For the circle, surjectivity on the fundamental group at one point supplies the lift of the identity by the covering-space lifting criterion. Conversely every diffeomorphism induces a surjection on based loops.

## Lean sources and verification

[SmoothSphereRecognition.lean](SmoothSphereRecognition.lean) imports Mathlib and includes the general manifold inverse-function theorem and both recognition criteria. [SmoothSphereDeskTarget.lean](SmoothSphereDeskTarget.lean) imports the Google DeepMind problem definitions and proves the equivalence for its exact list of dimensions.

Use Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Starting in the pinned formal-conjectures checkout, set `research_dir` to the absolute path of this directory and run the following commands. The ten axiom reports use propositional extensionality, classical choice and quotient soundness.

~~~sh
lake build +FormalConjectures.Millennium.Poincare
lake env lean -j1 --root="$research_dir" -o "$research_dir/SmoothSphereRecognition.olean" "$research_dir/SmoothSphereRecognition.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 --root="$1" "$1/SmoothSphereDeskTarget.lean"' _ "$research_dir"
~~~

The proof of simple connectivity included here is the project's polygonal approximation and stereographic projection argument by @jleguina. The path-connectedness argument follows the existing smooth-case reduction. The Euclidean inverse-function argument uses the open set of invertible derivatives, a technique also used in the project's smooth Schoenflies reduction. [Sphere simple connectivity](https://github.com/lefttosolve2/open-math-agents/blob/af5ef36fd7d149f0543eb27a257368098b484940/proofs/PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R1.H2.R1.H1.R1.H1.lean) · [Smooth-case reduction](https://github.com/lefttosolve2/open-math-agents/blob/af5ef36fd7d149f0543eb27a257368098b484940/reductions/PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R1.lean) · [Smooth local inverse](https://github.com/lefttosolve2/open-math-agents/blob/af5ef36fd7d149f0543eb27a257368098b484940/reductions/opg-smooth-4-dimensional-schoenflies-problem.R1.lean)
