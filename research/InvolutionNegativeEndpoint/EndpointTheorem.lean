import EndpointQuadrature

/-! Physical-coordinate endpoint value, quadratic remainder and right derivative of the infinite fraction. -/
namespace EndpointTheorem
open Real Set Filter EndpointParameters EndpointExpansion EndpointQuadrature
open scoped Topology
noncomputable section

def endpoint : ℝ := -1/2
def parameter (x : ℝ) := 2*arcosh ((-2*x)⁻¹)
def extension (x : ℝ) := if x=endpoint then limitValue else EndpointJacobi.value (size (parameter x))

theorem parameter_at : parameter endpoint=0 := by norm_num [parameter,endpoint,arcosh_zero]

theorem parameter_continuous : ContinuousAt parameter endpoint := by
  unfold parameter arcosh endpoint
  fun_prop (disch := norm_num)

theorem coordinates {x : ℝ} (lo : endpoint < x) (hi : x < 0) :
    0 < parameter x ∧ location (size (parameter x))=x := by
  have a : 0 < -2*x := by linarith
  have b : -2*x < 1 := by unfold endpoint at lo; linarith
  have gt : 1 < (-2*x)⁻¹ := (one_lt_inv₀ a).mpr b
  refine ⟨mul_pos (by norm_num) (arcosh_pos gt),?_⟩
  have ph := physical (parameter x)
  rw [chord,parameter,show 2*arcosh ((-2*x)⁻¹)/2=arcosh ((-2*x)⁻¹) by ring,cosh_arcosh gt.le,inv_inv] at ph
  unfold parameter
  linarith

theorem quadratic_remainder : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ x in 𝓝[>] endpoint,
    |extension x-limitValue-(2*linearCoefficient)*(x-endpoint)| ≤ M*(x-endpoint)^2 := by
  obtain ⟨M,p,b⟩ := endpoint_expansion
  have xlim : Tendsto (fun x : ℝ => x) (𝓝[>] endpoint) (𝓝 endpoint) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto parameter (𝓝[>] endpoint) (𝓝 0) := by
    rw [← parameter_at]
    exact parameter_continuous.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨4*M,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,xlim.eventually (Iio_mem_nhds (show endpoint < 0 by norm_num [endpoint])),
    hlim.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x mem neg small
  have lo : endpoint < x := mem
  obtain ⟨hp,hx⟩ := coordinates lo neg
  have est := b hp (le_of_lt small)
  rw [hx] at est
  have idn : 1+2*x=2*(x-endpoint) := by unfold endpoint; ring
  rw [idn] at est
  rw [extension,if_neg (ne_of_gt lo)]
  calc |EndpointJacobi.value (size (parameter x))-limitValue-2*linearCoefficient*(x-endpoint)| =
      |EndpointJacobi.value (size (parameter x))-limitValue-linearCoefficient*(2*(x-endpoint))| := by congr 1; ring
    _ ≤ _ := est.trans_eq (by ring)

theorem right_derivative :
    HasDerivWithinAt extension (4*(3*limitValue^2+limitValue-1)/9) (Ioi endpoint) endpoint := by
  have eq : 4*(3*limitValue^2+limitValue-1)/9 = 2*linearCoefficient := by rw [linear_in_value]; ring
  rw [eq,hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  obtain ⟨M,_,b⟩ := quadratic_remainder
  have idlim : Tendsto (fun x : ℝ => x) (𝓝[>] endpoint) (𝓝 endpoint) := tendsto_id.mono_left nhdsWithin_le_nhds
  have small : Tendsto (fun x : ℝ => M*(x-endpoint)) (𝓝[>] endpoint) (𝓝 0) := by
    simpa using (idlim.sub_const endpoint).const_mul M
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ small
  filter_upwards [self_mem_nhdsWithin,b] with x mem est
  have hp : 0 < x-endpoint := sub_pos.mpr mem
  have val0 : extension endpoint=limitValue := by simp [extension]
  rw [Real.dist_eq,slope_def_field,val0]
  have quotient : (extension x-limitValue)/(x-endpoint)-2*linearCoefficient =
      (extension x-limitValue-2*linearCoefficient*(x-endpoint))/(x-endpoint) := by field_simp
  rw [quotient,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact est.trans_eq (by ring)

theorem endpoint_value : extension endpoint = 2/(2+EndpointBessel.kAtTwo 0/EndpointBessel.kAtTwo 1) := by
  simpa [extension] using value_bessel

theorem right_limit : Tendsto extension (𝓝[>] endpoint) (𝓝 limitValue) := by
  have t := right_derivative.continuousWithinAt
  simpa only [show extension endpoint=limitValue by simp [extension]] using t.tendsto

end
end EndpointTheorem
