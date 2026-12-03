import A113010Candidates

/-! The second derivative of each logarithmic endpoint has the scale used by van der Corput's estimate. -/

namespace A113010Candidates
open Real

noncomputable def phaseSlope (x c : ℝ) : ℝ :=
  log 10 * (log x - 1 + c/x) / (log x)^2

noncomputable def phaseCurvature (x c : ℝ) : ℝ :=
  log 10 * (2-log x-(c/x)*(log x+2))/(x*(log x)^3)

theorem phase_deriv {x : ℝ} (hx : 1<x) (c : ℝ) :
    HasDerivAt (fun u => phase u c) (phaseSlope x c) x := by
  have hpos : 0<x := by linarith
  have hlog := (log_pos hx).ne'
  have h := (((hasDerivAt_id x).sub_const c).mul_const (log 10)).div
    (hasDerivAt_log hpos.ne') hlog
  apply h.congr_deriv
  dsimp [phaseSlope]
  field_simp
  ring

theorem slope_deriv {x : ℝ} (hx : 1<x) (c : ℝ) :
    HasDerivAt (fun u => phaseSlope u c) (phaseCurvature x c) x := by
  have hpos : 0<x := by linarith
  have hl := hasDerivAt_log hpos.ne'
  have hlog := (log_pos hx).ne'
  have hfrac := (hasDerivAt_const x c).div (hasDerivAt_id x) hpos.ne'
  have h := (((hl.sub_const 1).add hfrac).const_mul (log 10)).div (hl.pow 2) (pow_ne_zero _ hlog)
  apply h.congr_deriv
  dsimp [phaseCurvature]
  field_simp
  ring

theorem curvature_bounds {x c : ℝ} (hx : 1<x) (hl : 4≤log x) (hc : 0≤c) (hc' : c≤1) :
    log 10 / (2*x*(log x)^2) ≤ -phaseCurvature x c ∧
    -phaseCurvature x c ≤ 2*log 10 / (x*(log x)^2) := by
  have hp : 0<x := by linarith
  have hlog := log_pos hx
  have h10 : 0<log 10 := log_pos (by norm_num)
  have hcx : c/x ≤ 1 := (div_le_one hp).2 (by linarith)
  have hcx0 : 0 ≤ c/x := div_nonneg hc hp.le
  have hL : 0≤log x + 2 := by linarith
  have small : log x / 2 ≤ log x-2+(c/x)*(log x+2) := by
    linarith [mul_nonneg hcx0 hL]
  have large : log x-2+(c/x)*(log x+2) ≤ 2*log x := by
    linarith [mul_le_mul_of_nonneg_right hcx hL]
  have den : 0≤x*(log x)^3 := by positivity
  have rewrite_curv : -phaseCurvature x c = log 10*(log x-2+(c/x)*(log x+2))/(x*(log x)^3) := by
    unfold phaseCurvature
    ring
  rw [rewrite_curv]
  constructor
  · calc log 10 / (2*x*(log x)^2) = log 10*(log x/2)/(x*(log x)^3) := by field_simp
         _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left small h10.le) den
  · calc _ ≤ log 10*(2*log x)/(x*(log x)^3) :=
           div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left large h10.le) den
         _ = _ := by field_simp

end A113010Candidates
