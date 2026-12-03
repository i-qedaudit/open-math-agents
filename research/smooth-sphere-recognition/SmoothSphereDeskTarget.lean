import SmoothSphereRecognition
import FormalConjectures.Millennium.Poincare

/-! # A nonsingular-map criterion for the eight smooth Poincaré dimensions -/

noncomputable section
namespace SmoothSphereCover
open Function PoincareConjecture
open scoped ContDiff Manifold ContinuousMap
universe u

/-- A single map from the ordinary sphere. In dimension one we also require the
induced map on the fundamental group at one point to be surjective. -/
def RegularSphereMapTest (n : ℕ) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    M ≃ₕ StandardSphere n →
    ∃ f : C(StandardSphere n, M), ContMDiff (𝓡 n) (𝓡 n) ∞ f ∧
      (∀ x, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible) ∧
      (n = 1 → ∃ e : StandardSphere n, Surjective (FundamentalGroup.map f e))

/-- Exact equivalence for each of the eight dimensions in the assignment. -/
theorem smooth_known_dimension_iff (n : ℕ) (hkn : n ∈ SmoothTrueValues) :
    SmoothConjectureFor.{u} n ↔ RegularSphereMapTest.{u} n := by
  have hn : 0 < n := by
    cases n with
    | zero => simp [SmoothTrueValues] at hkn
    | succ k => exact Nat.zero_lt_succ k
  constructor
  · intro h M _ _ _ _ e
    obtain ⟨f, hf, hr, hπ⟩ := (sphere_diffeomorph_iff_regular_map_piOne hn e).1 (h M e)
    exact ⟨f, hf, hr, fun _ => hπ⟩
  · intro h M _ _ _ _ e
    obtain ⟨f, hf, hr, hπ⟩ := h M e
    by_cases hc : n = 1
    · exact (sphere_diffeomorph_iff_regular_map_piOne hn e).2 ⟨f, hf, hr, hπ hc⟩
    · exact (sphere_diffeomorph_iff_regular_map (by omega) e).2 ⟨f, hf, hr⟩

theorem smooth_known_cases_iff :
    (∀ n ∈ SmoothTrueValues, SmoothConjectureFor.{u} n) ↔
    (∀ n ∈ SmoothTrueValues, RegularSphereMapTest.{u} n) :=
  ⟨fun h n hn => (smooth_known_dimension_iff n hn).1 (h n hn),
   fun h n hn => (smooth_known_dimension_iff n hn).2 (h n hn)⟩

end SmoothSphereCover

#print axioms SmoothSphereCover.smooth_known_dimension_iff
#print axioms SmoothSphereCover.smooth_known_cases_iff
