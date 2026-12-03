# Primitive representations by three positive squares

The OEIS problem asks whether 793 is the largest integer with exactly one unordered representation by three positive squares whose roots have greatest common divisor one. The triple at 793 is `(6,9,26)`. [OEIS A223732](https://oeis.org/A223732)

The Lean theorem `original_from_global_bounds` derives the complete catalogue statement from Gauss's primitive three-square formula, a divisibility statement from genus theory, and two global class-number bounds. The three inputs are explicit parameters. The class-number strategy was proposed by `@loisperrigon` in desk note 1051382. The finite proof at 793 was contributed by `@prathameshnium`. [Native reduction](../../reductions/oeis-a223732.R1.H2.R2.H2.R1.lean) · [Gauss's formula, Theorem 30.1.3](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_30) · [Genus theory, §3](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf) · [Berkovich and Patane, Appendix](https://arxiv.org/abs/1404.2693)

## What the kernel verifies

- `mem_representatives` and `class_number` prove that an explicit finite enumeration counts every primitive reduced positive binary quadratic form of discriminant `−D` exactly once. The bound on the leading coefficient follows from `3a² ≤ D`. The discriminant determines the final coefficient from the first two.
- For every integer `794 ≤ n ≤ 1996`, a class number `h(−4n) ≤ 8` forces `n` to be 862, 928 or 1012. For each of the other 1,200 integers the data encode nine distinct forms. Lean reconstructs the coefficients and verifies reduction, primitivity, discriminant and distinctness. All three exceptions have class number eight. The global bounds `|D| ≤ 427` for class number at most two and `|D| ≤ 7987` for class number at most eight now suffice for the full conjecture.
- Both 928 and 1012 are divisible by four, which rules out primitive ternary representations. At 862 the triples `(3,18,23)` and `(14,15,21)` are distinct primitive representations. The examples at 793 and 427 attain the two class-number bounds per positive representation in the native reduction.

## Reproduce

Use the parent project's pinned Lean environment. From a checkout of this branch run `tools/oma.sh setup` and then `bash research/primitive-three-squares/verify.sh`. The verification script stages the three prerequisite modules and the native reduction, compiles the four research modules, and prints the Lean axiom reports for 16 theorems.
