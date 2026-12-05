import Mathlib

/-! Two elementary uniform logarithmic factorial estimates, including their error constants. -/

noncomputable section
namespace WronskianGrowth
open Real

theorem factorial_log_bounds (k : ℕ) (hk : 0<k) :
    (k : ℝ)*log k-k+1 ≤ log k.factorial ∧
    log k.factorial ≤ k*log k-k+1+log k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      norm_num
    have kp : (0 : ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero hz
    have sp : 0 < (k : ℝ)+1 := by positivity
    obtain ⟨lo,hi⟩ := ih (Nat.pos_of_ne_zero hz)
    have up := log_le_sub_one_of_pos (div_pos sp kp)
    have down := log_le_sub_one_of_pos (div_pos kp sp)
    rw [log_div sp.ne' kp.ne'] at up
    rw [log_div kp.ne' sp.ne'] at down
    have hu : (k : ℝ)*(log (k+1)-log k) ≤ 1 := by
      have z := mul_le_mul_of_nonneg_left up kp.le
      field_simp at z
      linarith
    have hl : 1 ≤ ((k : ℝ)+1)*(log (k+1)-log k) := by
      have z := mul_le_mul_of_nonneg_left down sp.le
      have hs : ((k : ℝ)+1)*(k/(k+1)-1) = -1 := by field_simp; ring
      rw [hs] at z
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
      log_mul sp.ne' (by exact_mod_cast k.factorial_ne_zero)]
    constructor <;> linarith

theorem factorial_log_per_row (k : ℕ) (hk : 0<k) :
    log k.factorial / k - log k ≤ -1 + (1+log k)/k := by
  have hp : (0 : ℝ)<k := by exact_mod_cast hk
  have he := (factorial_log_bounds k hk).2
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  field_simp [hp.ne']
  linarith

end WronskianGrowth
