import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Tactic

/-! The exact logarithmic mean of the constant-block Jacobi symbol on the unit circle. -/
namespace PoleLogarithmicSymbol
open Metric Real Complex

noncomputable def symbol (s : ℝ) (z : ℂ) : ℝ := s+s⁻¹-2*z.re

theorem unit_value {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : ‖z‖=1) :
    symbol s z = ‖z-(s:ℂ)‖^2/s := by
  have norm := congrArg (fun x : ℝ => x^2) hz
  simp only [Complex.sq_norm,Complex.normSq_apply,one_pow] at norm
  rw [symbol,eq_div_iff hs.ne',Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  field_simp
  nlinarith

theorem log_average {s : ℝ} (hs : 0 < s) (lt : s < 1) :
    circleAverage (fun z => Real.log (symbol s z)) 0 1 = -Real.log s := by
  have sn : ‖(s:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] using lt
  have eq : circleAverage (fun z => Real.log (symbol s z)) 0 1 =
      circleAverage (fun z : ℂ => (2:ℝ) • Real.log ‖z-(s:ℂ)‖ - Real.log s) 0 1 := by
    apply circleAverage_congr_sphere
    intro z hz
    have unit : ‖z‖=1 := by simpa [mem_sphere_iff_norm] using hz
    have ne : z-(s:ℂ) ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at unit; linarith)
    change Real.log (symbol s z) = (2:ℝ) • Real.log ‖z-(s:ℂ)‖ - Real.log s
    rw [unit_value hs unit,Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr ne)) hs.ne',Real.log_pow]
    norm_num
  have integrable : CircleIntegrable (fun z : ℂ => Real.log ‖z-(s:ℂ)‖) 0 1 :=
    circleIntegrable_log_norm_sub_const 1
  have I : CircleIntegrable (fun z : ℂ => (2:ℝ) • Real.log ‖z-(s:ℂ)‖) 0 1 := integrable.const_smul
  have J : CircleIntegrable (fun _ : ℂ => Real.log s) 0 1 := by fun_prop
  rw [eq,circleAverage_fun_sub I J,circleAverage_fun_smul,
    circleAverage_log_norm_sub_const₀ sn,circleAverage_const,smul_zero,zero_sub]

end PoleLogarithmicSymbol
