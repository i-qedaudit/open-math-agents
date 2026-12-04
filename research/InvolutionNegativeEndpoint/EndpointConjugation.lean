import EndpointProfile

/-! The conjugated profile satisfies a scalar equation with no first-derivative term. -/
namespace EndpointConjugation
open EndpointProfile Real
noncomputable section

def envelope (t : ℝ) := exp (-t/2)
def wave (t : ℝ) := envelope t*profile t
def first (t : ℝ) := envelope t*(velocity t-profile t/2)
def second (t : ℝ) := (exp t+1/4)*wave t
def thirdOrder (t : ℝ) := exp t*wave t+(exp t+1/4)*first t
def fourth (t : ℝ) := envelope t*(2*exp t*velocity t+(exp t+1/4)^2*profile t)

private theorem envelope_deriv (t : ℝ) : HasDerivAt envelope (-(envelope t)/2) t := by
  apply (((hasDerivAt_id t).neg.div_const 2).exp).congr_deriv
  dsimp [envelope]
  ring

theorem derivatives (t : ℝ) : HasDerivAt wave (first t) t ∧ HasDerivAt first (second t) t ∧
    HasDerivAt second (thirdOrder t) t ∧ HasDerivAt thirdOrder (fourth t) t := by
  have u := EndpointProfile.slope t
  have v := ode t
  have e := envelope_deriv t
  have a : HasDerivAt wave (first t) t := (e.mul u).congr_deriv (by dsimp [first]; ring)
  have b : HasDerivAt first (second t) t := (e.mul (v.sub (u.div_const 2))).congr_deriv (by dsimp [wave,second]; ring)
  have c : HasDerivAt second (thirdOrder t) t := (((hasDerivAt_exp t).add_const (1/4)).mul a).congr_deriv (by dsimp [thirdOrder])
  refine ⟨a,b,c,?_⟩
  exact (((hasDerivAt_exp t).mul a).add (((hasDerivAt_exp t).add_const (1/4)).mul b)).congr_deriv (by
    dsimp [wave,first,second,fourth]; ring)

theorem iterates : iteratedDeriv 2 wave=second ∧ iteratedDeriv 4 wave=fourth := by
  have a : deriv wave=first := funext (fun t => (derivatives t).1.deriv)
  have b : deriv first=second := funext (fun t => (derivatives t).2.1.deriv)
  have c : deriv second=thirdOrder := funext (fun t => (derivatives t).2.2.1.deriv)
  have d : deriv thirdOrder=fourth := funext (fun t => (derivatives t).2.2.2.deriv)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,a,b,c,d]
  exact ⟨trivial,trivial⟩

theorem regularity (n : ℕ) : ContDiff ℝ n wave := by
  unfold wave envelope
  exact ((contDiff_id.neg.div_const 2).exp).mul (smooth n).1

theorem envelope_identity (t : ℝ) : envelope t*(second t-wave t/4)=profile t := by
  have h : envelope t*envelope t*exp t=1 := by simp only [envelope,← exp_add]; ring_nf; exact exp_zero
  dsimp [second,wave]
  linear_combination (profile t)*h

theorem weighted (k : ℕ) (t : ℝ) :
    exp t^k*|profile t| ≤ (k.factorial:ℝ)^2/normalizer ∧
    exp t^k*|velocity t| ≤ ((1+k).factorial:ℝ)*k.factorial/normalizer := by
  have idn : exp t^k*exp (-(k:ℝ)*t)=1 := by rw [← exp_nat_mul,← exp_add,neg_mul,add_neg_cancel,exp_zero]
  have key (v A : ℝ) (h : |v|≤A*exp (-(k:ℝ)*t)) : exp t^k*|v|≤A := by
    apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    rw [mul_left_comm,idn,mul_one]
  exact ⟨key _ _ (decay k t).1,key _ _ (decay k t).2⟩

theorem uniform_fourth {t : ℝ} (ht : 0 ≤ t) : |fourth t| ≤ 20/normalizer := by
  have hp : 0 < exp t := exp_pos t
  have hi : 1 ≤ exp t := one_le_exp_iff.mpr ht
  have u : (exp t)^2*|profile t| ≤ 4/normalizer := by simpa [Nat.factorial,show (2:ℝ)^2=4 by norm_num] using (weighted 2 t).1
  have v : exp t*|velocity t| ≤ 2/normalizer := by simpa [Nat.factorial] using (weighted 1 t).2
  have g : (exp t+1/4)^2 ≤ 4*(exp t)^2 := by nlinarith [sq_nonneg (exp t-1)]
  have p : 0 < envelope t := exp_pos _
  have m : envelope t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [fourth,abs_mul,abs_of_pos p]
  apply (mul_le_mul m (abs_add_le _ _) (abs_nonneg _) zero_le_one).trans
  simp only [one_mul,abs_mul,abs_of_nonneg (sq_nonneg (exp t+1/4)),abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc 2*exp t*|velocity t|+(exp t+1/4)^2*|profile t| ≤ 2*(2/normalizer)+4*(4/normalizer) := by
         nlinarith [mul_le_mul_of_nonneg_right g (abs_nonneg (profile t))]
    _ = _ := by ring

end
end EndpointConjugation
