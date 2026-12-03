import Mathlib

/-! Convergence and the exact sum of a positive, eventually geometric descent series. -/

open Filter
open scoped Topology BigOperators

namespace DescentSeries

/-- A dyadic descent count has one exact geometric tail. -/
def Tail (x : ℕ → ℕ) (b N : ℕ) : Prop :=
  ∀ n ≥ N, x n ≠ 0 ∧ x (n + 1) = 2 ^ b * x n

theorem tail_formula {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) (n : ℕ) :
    x (n + N) = x N * (2 ^ b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, (h (n+N) (by omega)).2, ih, pow_succ]
    ring

theorem weighted_tail {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) (z : ℂ) (n : ℕ) :
    (x (n + N) : ℂ) * z ^ (n + N) =
      ((x N : ℂ) * z ^ N) * (((2 : ℂ) ^ b * z) ^ n) := by
  rw [tail_formula h, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, mul_pow]
  ring

theorem hasSum_on_disc {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) {z : ℂ}
    (hz : ‖(2 : ℂ) ^ b * z‖ < 1) :
    HasSum (fun n : ℕ ↦ (x n : ℂ) * z ^ n)
      (((x N : ℂ) * z ^ N) / (1 - (2 : ℂ) ^ b * z) +
        ∑ n ∈ Finset.range N, (x n : ℂ) * z ^ n) := by
  apply (hasSum_nat_add_iff N).mp
  have hgeom := (hasSum_geometric_of_norm_lt_one hz).mul_left ((x N : ℂ) * z ^ N)
  simpa only [← weighted_tail h, div_eq_mul_inv] using hgeom

theorem summable_iff {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) (z : ℂ) :
    (Summable fun n : ℕ ↦ (x n : ℂ) * z ^ n) ↔ ‖(2 : ℂ) ^ b * z‖ < 1 := by
  refine ⟨?_, fun hz ↦ (hasSum_on_disc h hz).summable⟩
  intro hs
  by_cases hz : z = 0
  · simp [hz]
  have hpos : (x N : ℂ) ≠ 0 := by exact_mod_cast (h N le_rfl).1
  have htail := (summable_nat_add_iff N).mpr hs
  have hscaled := (summable_congr (weighted_tail h z)).mp htail
  exact summable_geometric_iff_norm_lt_one.mp
    ((summable_mul_left_iff (mul_ne_zero hpos (pow_ne_zero N hz))).mp hscaled)

theorem summable_dyadic_iff {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) (t : ℕ) :
    (Summable fun n : ℕ ↦ (x n : ℂ) * (((2 : ℂ) ^ t)⁻¹) ^ n) ↔ b < t := by
  rw [summable_iff h, norm_mul, norm_inv, norm_pow, norm_pow]
  simp only [Complex.norm_ofNat, ← div_eq_mul_inv, div_lt_one (by positivity : 0 < (2 : ℝ) ^ t)]
  exact pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)

theorem exponent_iff_adjacent_tests {x : ℕ → ℕ} {b N : ℕ} (h : Tail x b N) (a : ℕ) :
    b = a ↔
      (¬ Summable fun n : ℕ ↦ (x n : ℂ) * (((2 : ℂ) ^ a)⁻¹) ^ n) ∧
      (Summable fun n : ℕ ↦ (x n : ℂ) * (((2 : ℂ) ^ (a + 1))⁻¹) ^ n) := by
  rw [summable_dyadic_iff h, summable_dyadic_iff h]
  omega

end DescentSeries

#print axioms DescentSeries.hasSum_on_disc
#print axioms DescentSeries.summable_iff
#print axioms DescentSeries.summable_dyadic_iff
#print axioms DescentSeries.exponent_iff_adjacent_tests
