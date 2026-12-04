import Mathlib

/-! Positive Laplace integrals defining the two continuum profile functions. -/
namespace EndpointLaplace
open Real Set MeasureTheory Filter
open scoped Topology

noncomputable def density (n : ℕ) (x t : ℝ) := (t⁻¹)^n*exp (-x/t)*exp (-t)
noncomputable def moment (n : ℕ) (x : ℝ) := ∫ t in Ioi 0, density n x t

theorem density_pos (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) : 0 < density n x t := by
  unfold density
  positivity

theorem bound (n : ℕ) {a x t : ℝ} (ha : 0 < a) (le : a ≤ x) (ht : 0 < t) :
    density n x t ≤ ((n.factorial:ℝ)/a^n)*exp (-t) := by
  have p := Real.pow_div_factorial_le_exp (a/t) (div_nonneg ha.le ht.le) n
  have fpos : (0:ℝ) < n.factorial := by positivity
  have base : (t⁻¹)^n*exp (-a/t) ≤ (n.factorial:ℝ)/a^n := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (pow_pos ha n)]
    rw [div_le_iff₀ fpos] at p
    convert p using 1 <;> ring
  have cmp : exp (-x/t) ≤ exp (-a/t) := exp_le_exp.mpr (by gcongr)
  unfold density
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left cmp (pow_nonneg (inv_nonneg.mpr ht.le) n)).trans base) (exp_pos _).le

theorem measurable (n : ℕ) (x : ℝ) : Measurable (density n x) := by unfold density; fun_prop

theorem integrable (n : ℕ) {x : ℝ} (hx : 0 < x) : IntegrableOn (density n x) (Ioi 0) := by
  have dom := (integrableOn_exp_neg_Ioi 0).const_mul ((n.factorial:ℝ)/x^n)
  apply dom.mono' (measurable n x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (density_pos n x ht)]
  exact bound n hx le_rfl ht

theorem moment_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < moment n x := by
  have pos : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ density n x t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (density_pos n x ht).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae pos (integrable n hx)).mpr
  have eq : Function.support (density n x) ∩ Ioi 0 = Ioi 0 := by
    ext t
    exact ⟨fun h => h.2,fun h => ⟨(density_pos n x h).ne',h⟩⟩
  rw [eq]
  simp

theorem partial_derivative (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => density n y t) (-density (n+1) x t) x := by
  have e := (((hasDerivAt_id x).neg.div_const t).exp.const_mul ((t⁻¹)^n)).mul_const (exp (-t))
  apply e.congr_deriv
  simp only [density,pow_succ,div_eq_mul_inv,Pi.neg_apply,id_eq,neg_mul,one_mul]
  ring

theorem derivative (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (moment n) (-moment (n+1) x) x := by
  let a := x/2
  have ha : 0 < a := half_pos hx
  let μ := volume.restrict (Ioi (0:ℝ))
  have near : Ioi a ∈ 𝓝 x := Ioi_mem_nhds (half_lt_self hx)
  have meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (density n y) μ :=
    .of_forall (fun y => (measurable n y).aestronglyMeasurable)
  have m' : AEStronglyMeasurable (fun t => -density (n+1) x t) μ :=
    (measurable (n+1) x).aestronglyMeasurable.neg
  let M (t : ℝ) := ((n+1).factorial:ℝ)/a^(n+1)*exp (-t)
  have bounded : ∀ᵐ t ∂μ, ∀ y∈Ioi a, ‖-density (n+1) y t‖ ≤ M t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    intro y hy
    rw [norm_neg,Real.norm_eq_abs,abs_of_pos (density_pos _ _ ht)]
    exact bound _ ha hy.le ht
  have dom : Integrable M μ := (integrableOn_exp_neg_Ioi 0).const_mul _
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le near meas (integrable n hx) m' bounded dom
    (.of_forall (fun t y _ => partial_derivative n y t))).2
  simpa only [moment,μ,integral_neg] using! d

/-- Inverting the integration variable and rescaling it identifies the second moment. -/
theorem reciprocal {x : ℝ} (hx : 0 < x) : moment 2 x = (moment 0 x)/x := by
  let g (y : ℝ) := density 0 x (x*y)
  have inverse := integral_comp_rpow_Ioi g (p:=-1) (by norm_num)
  have scale := integral_comp_mul_left_Ioi (density 0 x) 0 hx
  have identity : moment 2 x = ∫ t in Ioi (0:ℝ), (|(-1:ℝ)| * t^((-1:ℝ)-1)) • g (t^(-1:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have pt : 0 < t := ht
    have power : t^((-1:ℝ)-1) = (t⁻¹)^2 := by
      rw [show (-1:ℝ)-1 = -(2:ℕ) by norm_num,Real.rpow_neg pt.le,Real.rpow_natCast,inv_pow]
    change density 2 x t = (|(-1:ℝ)| * t^((-1:ℝ)-1)) • g (t^(-1:ℝ))
    rw [power,Real.rpow_neg_one]
    simp only [g,density,pow_zero,one_mul,abs_neg,abs_one,smul_eq_mul]
    have swap : -x/(x*t⁻¹) = -t := by field_simp
    rw [swap]
    rw [show -(x*t⁻¹) = -x/t by ring]
    ring
  rw [identity,inverse]
  simpa [g,moment,div_eq_mul_inv,mul_comm] using scale

end EndpointLaplace
