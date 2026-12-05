import PartialCounts
import Mathlib.Analysis.SpecificLimits.Basic

/-! Bounded discrepancy and the limiting number of crossing pairs per child label. -/

namespace Platt
open Filter
open scoped goldenRatio Topology
local notation "τ" => (φ ^ 2)⁻¹

theorem prefix_discrepancy {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) (n : ℕ) :
    |(Nat.card (CrossingBelow a n) : ℝ) - (n : ℝ) * ((k - 1 : ℕ) : ℝ) * τ| ≤
      2 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  obtain ⟨N, h, hh, rfl⟩ : ∃ N h, h < k ∧ n = k * N + h :=
    ⟨n / k, n % k, Nat.mod_lt _ hk, (Nat.div_add_mod n k).symm⟩
  let c : ℝ := (k - 1 : ℕ)
  let J : ℝ := (completed (N + 1) - completed N : ℕ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ τ := by positivity [Real.goldenRatio_pos]
  have ht1 : τ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos])
  have hj0 : 0 ≤ J := Nat.cast_nonneg _
  have hj1 : J ≤ 1 := by dsimp [J]; exact_mod_cast completed_step N
  have hl : (completed N : ℝ) ≤ N * τ := by
    simpa [completed, div_eq_mul_inv] using (Nat.floor_le (a := (N : ℝ) * τ) (by positivity))
  have hu : (N : ℝ) * τ < completed N + 1 := by
    simpa [completed, div_eq_mul_inv] using Nat.lt_floor_add_one ((N : ℝ) * τ)
  have hfloor : |(completed N : ℝ) - N * τ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hjump : |J - τ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hkc : 0 ≤ (k : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
  have hhc : 0 ≤ (h : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) hc
  have hle : (h : ℝ) * c ≤ k * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hh.le) hc
  rw [arbitrary_prefix_count hk ha hh.le]
  push_cast only [Nat.cast_add, Nat.cast_mul]
  change |k * c * (completed N : ℝ) + c * h * J - (k * N + h) * c * τ| ≤ 2 * k * c
  calc
    _ = |k * c * ((completed N : ℝ) - N * τ) + h * c * (J - τ)| := by congr 1; ring
    _ ≤ |k * c * ((completed N : ℝ) - N * τ)| + |h * c * (J - τ)| := abs_add_le _ _
    _ ≤ k * c * 1 + h * c * 1 := by
      rw [abs_mul ((k : ℝ) * c), abs_mul ((h : ℝ) * c), abs_of_nonneg hkc, abs_of_nonneg hhc]
      exact add_le_add (mul_le_mul_of_nonneg_left hfloor hkc) (mul_le_mul_of_nonneg_left hjump hhc)
    _ ≤ 2 * k * c := by linarith

theorem crossing_density {k : ℕ} (hk : 0 < k) {a : ℕ → ℕ} (ha : HasDelay k a) :
    Tendsto (fun n : ℕ => (Nat.card (CrossingBelow a n) : ℝ) / n)
      atTop (𝓝 (((k - 1 : ℕ) : ℝ) * τ)) := by
  let c : ℝ := (k - 1 : ℕ)
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (k : ℝ) * c))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he (x : ℝ) : x / n - c * τ = (x - n * c * τ) / n := by
    field_simp [hp.ne']
  change dist ((Nat.card (CrossingBelow a n) : ℝ) / n) (c * τ) ≤ _
  rw [Real.dist_eq, he, abs_div, abs_of_nonneg hp.le]
  exact div_le_div_of_nonneg_right (prefix_discrepancy hk ha n) hp.le

end Platt
