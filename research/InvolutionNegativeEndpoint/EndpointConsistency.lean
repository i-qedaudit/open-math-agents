import EndpointConjugation
import EndpointTaylor
import EndpointDiscrete

/-! A uniform second-order consistency estimate for the actual Laplace profile on every mesh cell. -/
namespace EndpointConsistency
open EndpointProfile EndpointConjugation EndpointTaylor EndpointParameters EndpointDiscrete EndpointVariational Real
noncomputable section

def sample (h : ℝ) (j : ℕ) := profile (j*h)
def stencil (h t : ℝ) :=
  sigma h*h*profile t+exp (-(t-h/2))/h*(profile t-profile (t-h))-
    exp (-(t+h/2))/h*(profile (t+h)-profile t)

theorem residual_eq {h : ℝ} (hh : 0 < h) (j : ℕ) :
    residual (weight h) (interior h) (sample h) j = stencil h (((j:ℝ)+1)*h) := by
  simp only [EndpointVariational.residual,EndpointVariational.diff,sample,(coefficients hh j).2,(coefficients hh j).1,(coefficients hh (j+1)).1,stencil,Nat.cast_add,Nat.cast_one]
  ring_nf

theorem conjugate {h : ℝ} (hh : 0 < h) (t : ℝ) :
    h*stencil h t = sigma h*h^2*profile t+
      envelope t*(2*cosh (h/2)*wave t-wave (t+h)-wave (t-h)) := by
  have product (a b : ℝ) : envelope t*exp a*exp b=exp (-t/2+a+b) := by rw [envelope,← exp_add,← exp_add]
  have plus : envelope t*wave (t+h)=exp (-(t+h/2))*profile (t+h) := by
    rw [wave,envelope,envelope,← mul_assoc,← exp_add]
    congr 2
    ring
  have minus : envelope t*wave (t-h)=exp (-(t-h/2))*profile (t-h) := by
    rw [wave,envelope,envelope,← mul_assoc,← exp_add]
    congr 2
    ring
  have center : envelope t*(2*cosh (h/2)*wave t)=
      (exp (-(t-h/2))+exp (-(t+h/2)))*profile t := by
    rw [cosh_eq,wave]
    have eq₁ := product (h/2) (-t/2)
    have eq₂ := product (-(h/2)) (-t/2)
    change envelope t*exp (h/2)*envelope t=exp _ at eq₁
    change envelope t*exp (-(h/2))*envelope t=exp _ at eq₂
    rw [show -t/2+h/2+ -t/2 = -(t-h/2) by ring] at eq₁
    rw [show -t/2+ -(h/2)+ -t/2 = -(t+h/2) by ring] at eq₂
    linear_combination (profile t)*eq₁+(profile t)*eq₂
  rw [mul_sub,mul_sub,center,plus,minus,stencil]
  field_simp
  ring

theorem defect {h t : ℝ} (hh : 0 < h) (cap : h ≤ 1) (ht : h ≤ t) :
    |stencil h t| ≤ (4/normalizer)*h^3*envelope t := by
  have tp := hh.le.trans ht
  have ep : 0 < envelope t := exp_pos _
  have ep1 : envelope t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have u : |profile t| ≤ (1/normalizer)*envelope t := by
    have bound : |profile t| ≤ (1/normalizer)*exp (-t) := by simpa using (EndpointProfile.decay 1 t).1
    exact bound.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity [normalization_pos]))
  have wave_bound : |wave t| ≤ 1/normalizer := by
    rw [wave,abs_mul,abs_of_pos ep]
    exact (mul_le_mul ep1 (u.trans ((mul_le_mul_of_nonneg_left ep1 (by positivity [normalization_pos])).trans_eq (mul_one _)))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have centralBound := central (t:=t) (regularity 4) hh (fun y hy => show |iteratedDeriv 4 wave y| ≤ 20/normalizer by
    rw [iterates.2]
    exact uniform_fourth (by linarith [hy.1]))
  rw [iterates.1] at centralBound
  obtain ⟨_,se,ce⟩ := mass_error hh cap
  have algebra : h*stencil h t = (sigma h-1)*h^2*profile t+
      envelope t*((2*cosh (h/2)-2-h^2/4)*wave t-
        (wave (t+h)+wave (t-h)-2*wave t-h^2*second t)) := by
    rw [conjugate hh]
    linear_combination -h^2*(envelope_identity t)
  have target : |h*stencil h t| ≤ (4/normalizer)*h^4*envelope t := by
    rw [algebra]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos ep,abs_of_nonneg (sq_nonneg h)]
    have termBound : |(2*cosh (h/2)-2-h^2/4)*wave t| ≤ h^4*(1/normalizer) := by
      rw [abs_mul]
      exact mul_le_mul ce wave_bound (abs_nonneg _) (by positivity)
    have work := (abs_sub ((2*cosh (h/2)-2-h^2/4)*wave t)
      (wave (t+h)+wave (t-h)-2*wave t-h^2*second t)).trans (add_le_add termBound centralBound)
    have a := mul_le_mul (mul_le_mul_of_nonneg_right se (sq_nonneg h)) u (abs_nonneg _) (by positivity)
    have b := mul_le_mul_of_nonneg_left work ep.le
    apply (add_le_add a b).trans
    have r : 0 ≤ h^4*envelope t*(normalizer)⁻¹ := by positivity [normalization_pos]
    simp only [div_eq_mul_inv] at *
    nlinarith only [r]
  rw [abs_mul,abs_of_pos hh] at target
  apply le_of_mul_le_mul_left (a:=h) _ hh
  exact target.trans_eq (by ring)

end
end EndpointConsistency
