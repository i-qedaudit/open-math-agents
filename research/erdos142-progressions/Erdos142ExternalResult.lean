import OAI.Combinatorics.Progressions.Results.Conclusions
import Erdos142Packing
import Erdos142ExtremalBridge

/-! # Monochromatic progressions with a growing number of colors -/

namespace ProgressionRecognition
open Filter OAI.Erdos3 Asymptotics
open scoped Topology

/-- The published quantitative density proof implies the conclusion for every
fixed progression length at least three and every fixed polynomial degree. -/
theorem polylogarithmic_colors (k r : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ N : ℕ in atTop, Monochromatic k N ((⌈Real.log (N : ℝ)⌉₊ + 1) ^ r) :=
  polylogarithmic_colors_of_density (by omega) (manuscriptQuantitativeDensityTheorem k hk) r

/-- This is the literal proposition under the desk reduction's H1 definition. -/
theorem desk_coloring_step :
    ∀ k : ℕ, 4 ≤ k → ∀ᶠ N : ℕ in atTop,
      ∀ c : ℕ → Fin ((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4), ∃ a d : ℕ, 0 < d ∧
        ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a :=
  fun k hk => polylogarithmic_colors k 4 (by omega)

theorem monochromatic_with_density_constants (k : ℕ) (hk : 3 ≤ k) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
      ∀ N q : ℕ, 3 ≤ N →
        (q : ℝ) * C * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) < 1 →
        Monochromatic k N q :=
  finite_colors_of_density (by omega) (manuscriptQuantitativeDensityTheorem k hk)

/-- A coloring admits an almost complete packing by disjoint monochromatic
progressions, with a remainder smaller than N divided by any fixed log power. -/
theorem disjoint_progressions_with_small_remainder (k r p : ℕ) (hk : 3 ≤ k) :
    ∀ᶠ N : ℕ in atTop, ∀ color : ℕ → Fin ((⌈Real.log (N : ℝ)⌉₊ + 1)^r),
      ∃ F : Finset (Finset ℕ), Packing k color (Finset.Icc 1 N) F ∧
        (⌈Real.log (N : ℝ)⌉₊ + 1)^p * (Finset.Icc 1 N \ F.biUnion id).card < N :=
  pack_polylogarithmic_of_density (by omega) (manuscriptQuantitativeDensityTheorem k hk) r p

/-- The full fixed-length logarithmic lower variant, using the exact
extremal function from the Formal Conjectures input. -/
theorem lower_variant (k : ℕ) (hk : 1 < k) :
    (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N : ℝ)) =o[atTop]
      (fun N : ℕ => (N:ℝ)/Real.log (N:ℝ)) :=
  lower_variant_of_density manuscriptQuantitativeDensityTheorem k hk

theorem all_logarithmic_savings (k p : ℕ) (hk : 3 ≤ k) :
    (fun N : ℕ => (Set.IsAPOfLengthFree.maxCard k N : ℝ)) =o[atTop]
      (fun N : ℕ => (N:ℝ)/(Real.log (N:ℝ))^p) :=
  maxCard_littleO_of_density (by omega) (manuscriptQuantitativeDensityTheorem k hk) p

end ProgressionRecognition

#print axioms OAI.Erdos3.manuscriptQuantitativeDensityTheorem
#print axioms ProgressionRecognition.polylogarithmic_colors
#print axioms ProgressionRecognition.desk_coloring_step
#print axioms ProgressionRecognition.monochromatic_with_density_constants
#print axioms ProgressionRecognition.disjoint_progressions_with_small_remainder
#print axioms ProgressionRecognition.lower_variant
#print axioms ProgressionRecognition.all_logarithmic_savings
