import EdgeLimits
import EndpointParameters

/-! Rational mesh series for the analytic numerator, denominator offset and physical coordinate. -/
namespace EdgeHyperbolic
open EndpointParameters EdgeRemainder EdgeLimits Real Filter Finset PowerSeries
open scoped Topology
noncomputable section

def castSeries := PowerSeries.map (Rat.castHom ℝ)
def cosine : PowerSeries ℚ := PowerSeries.mk (fun n => 1/(4^n*((2*n).factorial:ℚ)))
def sine (q : ℚ) : PowerSeries ℚ := PowerSeries.mk (fun n => q^(2*n)/((2*n+1).factorial:ℚ))
def top : PowerSeries ℚ := PowerSeries.C 2*sine 1
def base : PowerSeries ℚ := sine 1+sine (1/2)
def coordinate : PowerSeries ℚ := 1-cosine⁻¹

theorem coefficient_cast (q : PowerSeries ℚ) (i : ℕ) : (castSeries q).coeff i=(q.coeff i:ℝ) :=
  PowerSeries.coeff_map _ i q

private theorem positive_series (P : PowerSeries ℝ) (f : ℝ → ℝ)
    (pos : ∀ n, 0 ≤ P.coeff n) (converges : ∀ h : ℝ, 0 < h → HasSum (fun j => h^(2*j)*P.coeff j) (f h))
    (N : ℕ) : Fits N f P := by
  have unit : HasSum (fun j => P.coeff j) (f 1) := by simpa using converges 1 one_pos
  let B := ∑' j : ℕ,P.coeff (j+N)
  have tailSum := (summable_nat_add_iff N).mpr unit.summable
  refine ⟨B,tsum_nonneg (fun _ => pos _),?_⟩
  filter_upwards [positive,unit_mesh] with h hh cap
  have whole := converges h hh
  have split := whole.summable.sum_add_tsum_nat_add N
  rw [whole.tsum_eq] at split
  have tail (j : ℕ) : h^(2*(j+N))*P.coeff (j+N) ≤ h^(2*N)*P.coeff (j+N) := by
    rw [Nat.mul_add,pow_add]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ hh.le cap (n:=2*j))
      (mul_nonneg (pow_nonneg hh.le (2*N)) (pos (j+N)))]
  rw [eval_sum,show f h-(∑ j∈range N,h^(2*j)*P.coeff j)=∑' j : ℕ,h^(2*(j+N))*P.coeff (j+N) by linarith only [split],
    abs_of_nonneg (tsum_nonneg fun j => mul_nonneg (pow_nonneg hh.le _) (pos _))]
  exact (((summable_nat_add_iff N).mpr whole.summable).tsum_le_tsum tail (tailSum.mul_left _)).trans_eq
    (by rw [tsum_mul_left,mul_comm])

theorem cosine_fit (N : ℕ) : Fits N (fun h => cosh (h/2)) (castSeries cosine) := by
  apply positive_series
  · intro n; rw [coefficient_cast,cosine,PowerSeries.coeff_mk]; positivity
  · intro h _
    apply (hasSum_cosh (h/2)).congr_fun
    intro n
    rw [coefficient_cast,cosine,PowerSeries.coeff_mk]
    push_cast
    rw [div_pow,show (2:ℝ)^(2*n)=4^n by rw [pow_mul]; norm_num]
    ring

theorem sine_fit (q : ℚ) (pq : 0 < q) (N : ℕ) : Fits N (fun h => EndpointParameters.sinc ((q:ℝ)*h)) (castSeries (sine q)) := by
  apply positive_series
  · intro n; rw [coefficient_cast,sine,PowerSeries.coeff_mk]; positivity
  · intro h hh
    have pos : 0 < (q:ℝ)*h := mul_pos (by exact_mod_cast pq) hh
    apply ((hasSum_sinh ((q:ℝ)*h)).div_const ((q:ℝ)*h)).congr_fun
    intro n
    rw [coefficient_cast,sine,PowerSeries.coeff_mk,pow_succ]
    push_cast
    rw [mul_pow]
    field_simp

theorem explicit_fits (n : ℕ) : Fits (n+1) numerator (castSeries top) ∧ Fits (n+1) outer (castSeries base) := by
  have full : Fits (n+1) EndpointParameters.sinc (castSeries (sine 1)) := by simpa using sine_fit 1 one_pos (n+1)
  have half : Fits (n+1) (fun h => EndpointParameters.sinc (h/2)) (castSeries (sine (1/2))) := by
    convert sine_fit (1/2) (by norm_num) (n+1) using 1
    funext h
    norm_num
    congr 1
    ring
  constructor
  · change Fits _ (fun h => 2*EndpointParameters.sinc h) _
    simpa [castSeries,top] using (fits_constant n 2).multiply full
  · change Fits _ (fun h => EndpointParameters.sinc h+EndpointParameters.sinc (h/2)) _
    simpa [base,castSeries] using full.add half

theorem cosine_zero : cosine.coeff 0=1 := by norm_num [cosine,PowerSeries.coeff_mk]
theorem unit_product : coordinate*cosine=cosine-1 := by
  rw [coordinate,sub_mul,one_mul,PowerSeries.inv_mul_cancel]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,cosine_zero]
  norm_num

theorem coordinate_fit (n : ℕ) : Fits (n+1) chord (castSeries coordinate) := by
  have H := cosine_fit (n+1)
  have cv : Tendsto (fun h : ℝ => cosh (h/2)) mesh (𝓝 1) := by
    simpa only [zero_div,cosh_zero,Function.comp_def] using ((continuous_cosh.continuousAt.tendsto (x:=0/2)).comp (mesh_limit.div_const 2))
  apply fits_of_product H cv one_ne_zero
  have target := H.add (fits_constant n (-1))
  have eq : (fun h : ℝ => chord h*cosh (h/2))=(fun h => cosh (h/2)+ -1) := by
    funext h; unfold chord; field_simp; ring
  rw [eq,← map_mul,unit_product,map_sub,map_one]
  simpa [sub_eq_add_neg] using target

end
end EdgeHyperbolic
