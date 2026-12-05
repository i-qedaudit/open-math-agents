import CoprimeAsymptotic

open Filter
open scoped Topology

namespace CoprimeParts

/-- The source limit with its partition counts written out in mathlib types. -/
theorem source_limit :
    Tendsto (fun n : ℕ => (n : ℝ) *
        (Fintype.card {p : n.Partition // n.Coprime p.parts.card} : ℝ) /
        ((n.totient : ℝ) * (Fintype.card n.Partition : ℝ))) atTop (𝓝 1) :=
  conjecture_12_8

/-- The finite error estimate with the OEIS and partition counts expanded. -/
theorem source_bound {n : ℕ} (hn : 2 ≤ n) :
    |(Fintype.card {p : n.Partition // n.Coprime p.parts.card} : ℝ) -
      (n.totient : ℝ) / n * (Fintype.card n.Partition : ℝ)| ≤
      ((Fintype.card n.Partition - Fintype.card (n-2).Partition : ℕ) : ℝ) *
        (2 : ℝ)^n.primeFactors.card :=
  finite_discrepancy hn

/-- Both uniform quantifiers follow the single threshold on the partitioned integer. -/
theorem shifted_source_bound {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (hs' : s < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q t : ℕ, 0 < q → (q : ℝ) ≤ (n : ℝ)^A →
      |(q : ℝ) * (Fintype.card {p : n.Partition // q.Coprime (t + p.parts.card)} : ℝ) /
        ((q.totient : ℝ) * (Fintype.card n.Partition : ℝ)) - 1| ≤ C * (n : ℝ)^(-s) :=
  uniform_quantitative hA hs hs'

end CoprimeParts
