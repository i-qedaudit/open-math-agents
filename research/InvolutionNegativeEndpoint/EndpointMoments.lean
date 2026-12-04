import EndpointProfile

/-! Continuum action and the integrated fourth-order energy coefficient at the actual profile. -/
namespace EndpointMoments
open EndpointProfile Real MeasureTheory Set Filter
open scoped Topology

private theorem small {f : ℝ → ℝ} (a : ℝ) (bound : ∀ t, |f t| ≤ a*exp (-t)) :
    Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun t => (Real.norm_eq_abs _).symm ▸ bound t)
  simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul a

theorem limits : Tendsto profile atTop (𝓝 0) ∧ Tendsto velocity atTop (𝓝 0) ∧
    Tendsto (fun t => exp t*profile t) atTop (𝓝 0) := by
  constructor
  · apply small (1/normalizer)
    intro t
    simpa using (decay 1 t).1
  constructor
  · apply small (2/normalizer)
    intro t
    simpa [Nat.factorial] using (decay 1 t).2
  · apply small (4/normalizer)
    intro t
    have h : |profile t| ≤ (4/normalizer)*exp (-2*t) := by simpa [Nat.factorial,show (2:ℝ)^2 = 4 by norm_num] using (decay 2 t).1
    rw [abs_mul,abs_of_pos (exp_pos t)]
    apply (mul_le_mul_of_nonneg_left h (exp_pos t).le).trans_eq
    rw [mul_left_comm,← exp_add]
    ring_nf

noncomputable def action (t : ℝ) := exp (-t)*(velocity t)^2+(profile t)^2
noncomputable def primitive (t : ℝ) := (exp t/3+1/6)*(profile t)^2-
    ((velocity t)^2+profile t*velocity t)/3

private theorem action_slope (t : ℝ) :
    HasDerivAt (fun t => exp (-t)*profile t*velocity t) (action t) t := by
  apply (((((hasDerivAt_id t).neg.exp).mul (slope t)).mul (ode t))).congr_deriv
  simp only [id_eq,Pi.neg_apply,Pi.mul_apply,action]
  rw [exp_neg]
  field_simp
  ring

private theorem primitive_slope (t : ℝ) : HasDerivAt primitive (-(velocity t)^2) t := by
  have h := ((((hasDerivAt_exp t).div_const 3).add_const (1/6)).mul ((slope t).pow 2)).sub
    ((((ode t).pow 2).add ((slope t).mul (ode t))).div_const 3)
  exact h.congr_deriv (by simp only [Pi.pow_apply]; ring)

private theorem p_limit : Tendsto primitive atTop (𝓝 0) := by
  rcases limits with ⟨u,v,w⟩
  have eq : primitive = fun t => (exp t*profile t)*profile t/3+(profile t)^2/6-
        ((velocity t)^2+profile t*velocity t)/3 := by funext t; unfold primitive; ring
  rw [eq]
  simpa using ((((w.mul u).div_const 3).add ((u.pow 2).div_const 6)).sub
    (((v.pow 2).add (u.mul v)).div_const 3))

private theorem integrals :
    IntegrableOn action (Ioi 0) ∧ IntegrableOn (fun t => (velocity t)^2) (Ioi 0) ∧
    IntegrableOn (fun t => 2*profile t*velocity t) (Ioi 0) := by
  rcases limits with ⟨u,v,_⟩
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => action_slope x)
    (fun x _ => by unfold action; positivity) (by simpa using (tendsto_exp_neg_atTop_nhds_zero.mul u).mul v),?_,?_⟩
  · apply integrableOn_Ioi_deriv_of_nonneg' (g:=fun t => -primitive t) (l:=0)
      (fun t _ => ((primitive_slope t).neg.congr_deriv (neg_neg _)))
      (fun t _ => sq_nonneg _)
    simpa using p_limit.neg
  · apply integrableOn_Ioi_deriv_of_nonpos' (g:=fun t => (profile t)^2) (l:=0)
      (fun t _ => ((slope t).pow 2).congr_deriv (by ring))
    · intro t _
      have hp : 0 < profile t := div_pos (EndpointLaplace.moment_pos 0 (exp_pos t)) normalization_pos
      have hv : velocity t < 0 := div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos t)) (EndpointLaplace.moment_pos 1 (exp_pos t))) normalization_pos
      exact (mul_neg_of_pos_of_neg (by positivity) hv).le
    · simpa using u.pow 2

theorem total_action : (∫ t in Ioi (0:ℝ), action t) = constant := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => action_slope t) integrals.1
    (by simpa using (tendsto_exp_neg_atTop_nhds_zero.mul limits.1).mul limits.2.1 :
      Tendsto (fun t => exp (-t)*profile t*velocity t) atTop (𝓝 0))
  simpa [at_zero.1,at_zero.2] using h

theorem unweighted : (∫ t in Ioi (0:ℝ), (velocity t)^2) = 1/2+(constant-constant^2)/3 := by
  have lim : Tendsto (fun t => -primitive t) atTop (𝓝 0) := by simpa using p_limit.neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => (primitive_slope t).neg.congr_deriv (neg_neg _))
    integrals.2.1 lim
  rw [h]
  simp [primitive,at_zero.1,at_zero.2]
  ring

theorem cross_term : (∫ t in Ioi (0:ℝ), 2*profile t*velocity t) = -1 := by
  have d (t : ℝ) : HasDerivAt (fun t => (profile t)^2) (2*profile t*velocity t) t :=
    ((slope t).pow 2).congr_deriv (by ring)
  have lim : Tendsto (fun t => (profile t)^2) atTop (𝓝 0) := by simpa using limits.1.pow 2
  simpa [at_zero.1] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => d t) integrals.2.2 lim

noncomputable def correction (t : ℝ) := exp (-t)*velocity t*((1+exp t)*velocity t+2*exp t*profile t)+(profile t)^2

theorem total_correction : (∫ t in Ioi (0:ℝ), correction t) =
    constant + (1/2+(constant-constant^2)/3) - 1 := by
  have same (t : ℝ) : correction t = (action t+(velocity t)^2)+2*profile t*velocity t := by
    unfold correction action
    rw [exp_neg]
    field_simp
    ring
  have sum : IntegrableOn (fun t => action t+(velocity t)^2) (Ioi 0) := integrals.1.add integrals.2.1
  simp_rw [same]
  rw [integral_add sum integrals.2.2,integral_add integrals.1 integrals.2.1,total_action,unweighted,cross_term]
  ring

theorem boundary_derivatives :
    HasDerivAt (fun t => exp (-t)*(velocity t)^2) (constant^2-2*constant) 0 ∧
    HasDerivAt (fun t => (profile t)^2) (-2*constant) 0 := by
  have d := (((hasDerivAt_id (0:ℝ)).neg.exp).mul ((ode 0).pow 2))
  constructor
  · exact d.congr_deriv (by simp only [Pi.neg_apply,id_eq,Pi.pow_apply,neg_zero,exp_zero,at_zero.1,at_zero.2]; ring)
  · exact ((EndpointProfile.slope 0).pow 2).congr_deriv (by rw [at_zero.1,at_zero.2]; ring)

theorem coefficient :
    (constant^2-2*constant)/24-(-2*constant)/12+(∫ t in Ioi (0:ℝ), correction t)/12 =
      (constant^2+14*constant-3)/72 := by rw [total_correction]; ring

end EndpointMoments
