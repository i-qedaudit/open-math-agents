import EndpointProfile

/-! Identification of the endpoint constant with the real Bessel K integrals at argument two. -/
namespace EndpointBessel
open Real Set MeasureTheory EndpointLaplace EndpointProfile

/-- DLMF 10.32.9 at argument two. -/
noncomputable def kAtTwo (n : ℕ) := ∫ t in Ioi (0:ℝ), exp (-2*cosh t)*cosh (n*t)

private noncomputable def line (n : ℕ) (t : ℝ) := exp t*density n 1 (exp t)

private theorem transformed (n : ℕ) : Integrable (line n) ∧ moment n 1 = ∫ t, line n t := by
  have image : exp '' (univ : Set ℝ) = Ioi 0 := by rw [image_univ,range_exp]
  have di := fun (x : ℝ) (_ : x ∈ (univ : Set ℝ)) => (hasDerivAt_exp x).hasDerivWithinAt (s:=univ)
  have inj : InjOn exp univ := exp_injective.injOn
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ di inj (density n 1)
  have e := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ di inj (density n 1)
  simp only [image,abs_of_pos (exp_pos _),smul_eq_mul,integrableOn_univ,Measure.restrict_univ] at h e
  exact ⟨h.mp (integrable n one_pos),e⟩

private theorem fold (n : ℕ) :
    moment n 1 = ∫ t in Ioi (0:ℝ), line n t+line n (-t) := by
  obtain ⟨hi,eq⟩ := transformed n
  rw [eq,← integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hi,compl_Ioi]
  have neg : (∫ t in Iic (0:ℝ),line n t) = ∫ t in Ioi (0:ℝ),line n (-t) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi 0 (line n)).symm
  rw [neg,integral_add hi.integrableOn hi.comp_neg.integrableOn]

private theorem exponential (t : ℝ) :
    exp (-1/exp t)*exp (-exp t) = exp (-2*cosh t) := by
  rw [← exp_add,cosh_eq,exp_neg]
  congr 1
  ring

private theorem one_line (t : ℝ) : line 1 t = exp (-2*cosh t) := by
  unfold line density
  rw [pow_one,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',one_mul,exponential]

private theorem zero_line (t : ℝ) : line 0 t = exp t*exp (-2*cosh t) := by
  simp only [line,density,pow_zero,one_mul,exponential]

theorem integral_one : moment 1 1 = 2*kAtTwo 0 := by
  rw [fold,kAtTwo,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp [one_line,two_mul]

theorem integral_zero : moment 0 1 = 2*kAtTwo 1 := by
  rw [fold,kAtTwo,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [Nat.cast_one,one_mul]
  rw [zero_line,zero_line,cosh_neg]
  rw [← add_mul,cosh_eq]
  ring

theorem ratio : constant = kAtTwo 0/kAtTwo 1 := by
  rw [constant,normalizer,integral_one,integral_zero]
  ring

end EndpointBessel
