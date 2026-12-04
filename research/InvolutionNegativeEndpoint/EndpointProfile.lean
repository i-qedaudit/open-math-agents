import EndpointLaplace

/-! The normalized continuum profile and exact decay of its defining integrals. -/
namespace EndpointProfile
open Real Set MeasureTheory Filter EndpointLaplace
open scoped Topology

theorem tail_bound (n k : ℕ) {x : ℝ} (hx : 0 < x) :
    moment n x ≤ ((n+k).factorial:ℝ)/x^(n+k)*(k.factorial:ℝ) := by
  let c := ((n+k).factorial:ℝ)/x^(n+k)
  have whole : IntegrableOn (fun t : ℝ => exp (-t)*t^k) (Ioi 0) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using
      GammaIntegral_convergent (s:=(k:ℝ)+1) (by positivity)
  have value : (∫ t in Ioi (0:ℝ), exp (-t)*t^k) = k.factorial := by
    have h := Gamma_eq_integral (s:=(k:ℝ)+1) (by positivity)
    simpa only [add_sub_cancel_right,Real.rpow_natCast,Gamma_nat_eq_factorial] using h.symm
  have cmp : moment n x ≤ ∫ t in Ioi (0:ℝ), c*(exp (-t)*t^k) := by
    apply integral_mono_ae (integrable n hx) (whole.const_mul c)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have p : 0 < t := ht
    have b := mul_le_mul_of_nonneg_right (bound (n+k) hx le_rfl p) (pow_nonneg p.le k)
    have cancel : density (n+k) x t*t^k = density n x t := by
      unfold density
      rw [pow_add,inv_pow,inv_pow]
      field_simp
    rw [cancel] at b
    calc density n x t ≤ (c*exp (-t))*t^k := b
      _ = _ := by ring
  rwa [integral_const_mul,value] at cmp

noncomputable def normalizer := moment 0 1
noncomputable def constant := moment 1 1/normalizer
noncomputable def profile (t : ℝ) := moment 0 (exp t)/normalizer
noncomputable def velocity (t : ℝ) := -exp t*moment 1 (exp t)/normalizer

theorem normalization_pos : 0 < normalizer := moment_pos 0 one_pos

theorem at_zero : profile 0 = 1 ∧ velocity 0 = -constant := by
  simp [profile,velocity,constant,normalizer,(moment_pos 0 one_pos).ne',neg_div]

theorem constant_bounds : 0 < constant ∧ constant ≤ 1 := by
  refine ⟨div_pos (moment_pos 1 one_pos) normalization_pos, (div_le_one normalization_pos).mpr ?_⟩
  have h : 0 ≤ ∫ t in Ioi (0:ℝ), (density 0 1 t+density 2 1 t)-2*density 1 1 t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t _
    change (0:ℝ) ≤ _
    simp only [density,pow_zero,pow_one,one_mul]
    nlinarith [mul_nonneg (sq_nonneg (1-t⁻¹)) (mul_pos (exp_pos (-1/t)) (exp_pos (-t))).le]
  have hi : IntegrableOn (fun t => density 0 1 t+density 2 1 t) (Ioi 0) :=
    (integrable 0 one_pos).add (integrable 2 one_pos)
  rw [integral_sub hi ((integrable 1 one_pos).const_mul 2),
    integral_add (integrable 0 one_pos) (integrable 2 one_pos),integral_const_mul] at h
  change 0 ≤ moment 0 1+moment 2 1-2*moment 1 1 at h
  rw [reciprocal one_pos,div_one] at h
  change moment 1 1 ≤ moment 0 1
  linarith

theorem slope (t : ℝ) : HasDerivAt profile (velocity t) t := by
  have d := (((derivative 0 (exp_pos t)).comp t (hasDerivAt_exp t)).div_const normalizer)
  apply d.congr_deriv
  dsimp [velocity]
  ring

theorem ode (t : ℝ) : HasDerivAt velocity (velocity t+exp t*profile t) t := by
  have d := (((hasDerivAt_exp t).neg.mul ((derivative 1 (exp_pos t)).comp t (hasDerivAt_exp t))).div_const normalizer)
  apply d.congr_deriv
  simp only [Function.comp_apply,Pi.neg_apply,velocity,profile,reciprocal (exp_pos t)]
  field_simp

theorem third (t : ℝ) :
    HasDerivAt (fun v => velocity v+exp v*profile v) ((1+exp t)*velocity t+2*exp t*profile t) t := by
  exact ((ode t).add ((hasDerivAt_exp t).mul (slope t))).congr_deriv (by ring)

theorem smooth (n : ℕ) : ContDiff ℝ n profile ∧ ContDiff ℝ n velocity := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (slope t).continuousAt),
      contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (ode t).continuousAt)⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    constructor
    · exact (contDiff_succ_iff_deriv).mpr ⟨fun t => (slope t).differentiableAt,by simp,
        by simpa only [funext (fun t => (slope t).deriv)] using ih.2⟩
    · apply contDiff_succ_iff_deriv.mpr
      refine ⟨fun t => (ode t).differentiableAt,by simp,?_⟩
      rw [funext (fun t => (ode t).deriv)]
      exact ih.2.add (contDiff_exp.mul ih.1)

theorem decay (k : ℕ) (t : ℝ) :
    |profile t| ≤ ((k.factorial:ℝ)^2/normalizer)*exp (-(k:ℝ)*t) ∧
    |velocity t| ≤ (((1+k).factorial:ℝ)*k.factorial/normalizer)*exp (-(k:ℝ)*t) := by
  have p := tail_bound 0 k (exp_pos t)
  have v := tail_bound 1 k (exp_pos t)
  have positive := moment_pos 0 (exp_pos t)
  have velocity_pos := moment_pos 1 (exp_pos t)
  have eq : exp (-(k:ℝ)*t) = (exp t^k)⁻¹ := by
    rw [neg_mul,exp_neg,exp_nat_mul]
  rw [eq,profile,velocity,abs_of_pos (div_pos positive normalization_pos),
    abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos t)) velocity_pos) normalization_pos)]
  simp only [zero_add] at p
  have u := div_le_div_of_nonneg_right p normalization_pos.le
  have z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left v (exp_pos t).le) normalization_pos.le
  constructor
  · exact u.trans_eq (by ring)
  · rw [neg_mul,neg_div,neg_neg]
    exact z.trans_eq (by rw [pow_add,pow_one]; field_simp)

end EndpointProfile
