import Mathlib

/-! The rational parameter change between the Jacobi matrix and the original counting series. -/
namespace PoleParameterChange
open Real Filter
open scoped Topology

noncomputable def location (s : ℝ) := s/(1+s^2)
noncomputable def stepSize (s : ℝ) := -Real.log (s^2)
noncomputable def kappa (s : ℝ) := (1-s^2)^2/s^2

theorem distance (s : ℝ) : 1/2-location s = (1-s)^2/(2*(1+s^2)) := by
  unfold location
  field_simp
  ring

theorem strict {s t : ℝ} (hs : 0 < s) (lt : s < t) (ht : t < 1) : location s < location t := by
  unfold location
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have a : 0 < 1-s*t := by nlinarith [mul_pos hs (sub_pos.mpr ht)]
  nlinarith [mul_pos (sub_pos.mpr lt) a]

theorem range {s : ℝ} (hs : 0 < s) (lt : s < 1) : 0 < location s ∧ location s < 1/2 := by
  constructor
  · unfold location; positivity
  · apply sub_pos.mp
    rw [distance]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr lt)) (by positivity)

theorem logarithmic_step {s : ℝ} (hs : 0 < s) (lt : s < 1) :
    0 < stepSize s ∧ Real.exp (-(stepSize s)) = s^2 := by
  unfold stepSize
  constructor
  · apply neg_pos.mpr
    exact Real.log_neg (by positivity) (by nlinarith [mul_pos hs (sub_pos.mpr lt)])
  · rw [neg_neg,Real.exp_log (by positivity)]

theorem log_kappa {s : ℝ} (hs : 0 < s) (lt : s < 1) :
    -Real.log (kappa s)-Real.log s = -2*Real.log (1-s^2)+Real.log s := by
  have h : 0 < 1-s^2 := by nlinarith [mul_pos hs (sub_pos.mpr lt)]
  rw [kappa,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  ring

end PoleParameterChange
