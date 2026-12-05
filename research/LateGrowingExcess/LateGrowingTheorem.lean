import FirstCorrection
import FixedLatticeLimit
import LatticeConcentration

namespace LateGrowing

open Filter
open scoped Topology

noncomputable section

theorem density_nonneg (s : ℕ) : 0 ≤ density s := by
  cases s with
  | zero => simp [density]
  | succ k =>
    apply ge_of_tendsto (odd_fixed_limit _ (by omega))
    exact Filter.Eventually.of_forall (fun _ => by unfold zeroProbability; positivity)

theorem density_series_summable : Summable (fun s : ℕ => density s / s) := by
  apply Summable.of_nonneg_of_le (fun s => div_nonneg (density_nonneg s) (Nat.cast_nonneg _)) _ (summable_envelope 48)
  intro s
  cases s with
  | zero => simp [envelope]
  | succ k =>
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply le_of_tendsto (odd_fixed_limit _ (by omega))
    filter_upwards [odd_length_tendsto.eventually_ge_atTop (2*(k+1))] with n hn
    exact uniform_lattice_bound _ _ (by omega) hn

theorem even_density_series_summable : Summable (fun s : ℕ => evenDensity s / s) := by
  apply Summable.of_nonneg_of_le _ _ density_series_summable
  · intro s
    unfold evenDensity
    split_ifs
    · exact div_nonneg (density_nonneg _) (Nat.cast_nonneg _)
    · simp
  · intro s
    unfold evenDensity
    split_ifs
    · exact le_rfl
    · simpa using div_nonneg (density_nonneg s) (Nat.cast_nonneg (α:=ℝ) s)

/-- The parity limits, their separation, and the eventual strict comparison. -/
theorem first_corrections :
    Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)*excess (2*k+1)) atTop (𝓝 oddConstant) ∧
    Tendsto (fun k : ℕ => ((2*k+2 : ℕ):ℝ)*excess (2*k+2)) atTop (𝓝 evenConstant) ∧
    1/2 ≤ evenConstant ∧ evenConstant+1 ≤ oddConstant ∧
    ∀ᶠ k : ℕ in atTop, excess (2*k+2) < excess (2*k+1) ∧ excess (2*k+2) < excess (2*k+3) :=
  first_corrections_of_lattice_estimates (K := 48) (by norm_num)
    uniform_lattice_bound odd_fixed_limit even_fixed_limit

theorem odd_permutation_limit :
    Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)*
      (((lateWords (2*k+1)).card:ℝ)/(2*k).factorial-1)) atTop (𝓝 (∑' s : ℕ, density s / s)) := by
  simpa only [excess, a, Nat.add_sub_cancel, oddConstant] using first_corrections.1

theorem even_permutation_limit :
    Tendsto (fun k : ℕ => ((2*k+2 : ℕ):ℝ)*
      (((lateWords (2*k+2)).card:ℝ)/(2*k+1).factorial-1)) atTop (𝓝 (∑' s : ℕ, evenDensity s / s)) := by
  exact first_corrections.2.1

theorem eventual_permutation_comparison :
    ∀ᶠ k : ℕ in atTop,
      ((lateWords (2*k+2)).card:ℝ)/(2*k+1).factorial < ((lateWords (2*k+1)).card:ℝ)/(2*k).factorial ∧
      ((lateWords (2*k+2)).card:ℝ)/(2*k+1).factorial < ((lateWords (2*k+3)).card:ℝ)/(2*k+2).factorial := by
  filter_upwards [first_corrections.2.2.2.2] with k h
  exact ⟨(sub_lt_sub_iff_right (1:ℝ)).mp h.1, (sub_lt_sub_iff_right (1:ℝ)).mp h.2⟩

end

end LateGrowing
