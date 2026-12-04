import EdgeGrid

/-! All-order approximation of the exact infinite admittance by two affine boundary series. -/
namespace EdgeCapacity
open EdgeForms EdgeCorrectors EdgeGrid EdgeConvolution EdgeWronskian EndpointSampling EndpointDiscrete
open EndpointVariational Real Finset Filter
noncomputable section

theorem estimate (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    |capacity h*trial N h 0-truncSeries N h (fun j => val (fluxForm j) 0)| ≤ K*h^(2*N+2) := by
  obtain ⟨A,a,err⟩ := trial_residual N
  obtain ⟨B,b,cur⟩ := trial_current N
  refine ⟨2*A+B,by positivity,fun h hh cap => ?_⟩
  let u (j : ℕ) := trial N h (j*h)
  have hr (n : ℕ) : (∑ j∈range n,|EndpointVariational.residual (weight h) (interior h) u j|) ≤ A*h^(2*N+2) := by
    have pt (j : ℕ) : |EndpointVariational.residual (weight h) (interior h) u j| ≤
        A*h^(2*N+2)*(h*exp (-(((j:ℝ)+1)*h))) := by
      have t := err (((j:ℝ)+1)*h) h (by positivity) hh cap
      rw [trial_stencil,← grid_residual hh j,abs_mul,abs_of_pos hh] at t
      apply le_of_mul_le_mul_left (a:=h) _ hh
      apply t.trans_eq
      rw [show 2*N+4=2*N+2+2 by omega,pow_add]
      ring
    apply (sum_le_sum (fun j _ => pt j)).trans
    simp_rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (mesh_mass h n) (by positivity)).trans_eq (mul_one _)
  obtain ⟨ap,ac,ad⟩ := weight_bounds hh
  have mp : 0 < interior h := by
    rw [(coefficients hh 0).2]
    exact mul_pos (lt_of_lt_of_le zero_lt_one (EndpointParameters.mass_error hh cap).1) hh
  have current := current_error (c:=interior h/2) ap mp ac ad (sample_small hh N) hr
  change |capacity h*u 0-(interior h/2*u 0-weight h 0*(u 1-u 0))| ≤ _ at current
  simp only [u,Nat.cast_zero,zero_mul,Nat.cast_one,one_mul,boundary_identity hh] at current
  rw [← trial_boundary,← trial_stencil] at current
  have root : |stencilSum N h 0/(2*h)| ≤ A*h^(2*N+2) := by
    have t := err 0 h le_rfl hh cap
    simp only [neg_zero,exp_zero,mul_one] at t
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*h),div_le_iff₀ (by positivity)]
    apply t.trans
    rw [show 2*N+4=2*N+2+2 by omega,pow_add]
    nlinarith [mul_le_mul_of_nonneg_left (show h^2 ≤ 2*h by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr cap)]) (show 0 ≤ A*h^(2*N+2) by positivity)]
  have middle := abs_sub_le (capacity h*trial N h 0) (boundarySum N h+stencilSum N h 0/(2*h)) (boundarySum N h)
  rw [add_sub_cancel_left] at middle
  apply (abs_sub_le _ (boundarySum N h) _).trans
  exact (add_le_add (middle.trans (add_le_add current root)) (cur h hh cap)).trans_eq (by ring)

end
end EdgeCapacity
