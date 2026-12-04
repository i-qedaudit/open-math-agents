import EdgeEvaluation
import EdgeSeries
import EdgeCapacity
import EndpointTheorem

/-! Boundary trace and flux estimates for the actual value of the infinite continued fraction. -/
namespace EdgeBridge
open EdgeRemainder EdgeLimits EdgeEvaluation EdgeHyperbolic EdgeScalarData EdgeSeries EdgeTraces
open EdgeForms EdgeCorrectors EdgeConvolution EndpointParameters EndpointDiscrete EndpointExpansion
open Finset Filter
open scoped Topology
noncomputable section

def profile (f : ℕ → Form) := lanes (PowerSeries.mk (fun j => constantTerm (f j)))
    (PowerSeries.mk (fun j => linearTerm (f j))) limitValue

theorem profile_trace (f : ℕ → Form) (N : ℕ) (h : ℝ) :
    evalTrunc (N+1) (profile f) h=limitValue*truncSeries N h (fun j => val (f j) 0) := by
  rw [eval_sum,truncSeries,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [profile,lane_coeff,PowerSeries.coeff_mk,PowerSeries.coeff_mk,evaluation]
  ring

def T (N : ℕ) := evalTrunc (N+1) (profile family)
def phi (N : ℕ) := evalTrunc (N+1) (profile fluxForm)
def G (N : ℕ) (h : ℝ) := EndpointParameters.numerator h*T N h
def H (N : ℕ) (h : ℝ) := outer h*T N h+phi N h
def F (h : ℝ) := EndpointJacobi.value (size h)

theorem numerator_fits (N : ℕ) : Fits (N+1) (G N) (lanes data.g0 data.g1 limitValue) := by
  have t := (explicit_fits N).1.multiply (exact_trunc (N+1) (profile family))
  change Fits (N+1) (G N) (castSeries top*profile family) at t
  rw [mul_comm (castSeries top),profile,lane_mul] at t
  simpa only [data,EdgeScalarData.numerator,traces,mul_comm top] using t

theorem denominator_fits (N : ℕ) : Fits (N+1) (H N) (lanes data.h0 data.h1 limitValue) := by
  have t := ((explicit_fits N).2.multiply (exact_trunc (N+1) (profile family))).add
    (exact_trunc (N+1) (profile fluxForm))
  change Fits (N+1) (H N) (castSeries base*profile family+profile fluxForm) at t
  rw [mul_comm,profile,lane_mul,profile,lane_add] at t
  simpa only [data,EdgeScalarData.denominator,traces,fluxes,mul_comm base] using t

theorem denominator_limit (N : ℕ) : Tendsto (H N) mesh (𝓝 2) := by
  have t := fits_limit (denominator_fits N)
  simpa only [lane_coeff,data.h00,data.h10,Rat.cast_ofNat,Rat.cast_zero,zero_mul,add_zero] using t

theorem fraction_bounded : Small 0 F := by
  obtain ⟨A,p,e⟩ := (explicit_fits 0).1.bounded
  refine ⟨A,p,?_⟩
  filter_upwards [e,positive,unit_mesh] with h ht hh cap
  have lo := (uniform_bounds hh cap).2.2
  have cp := capacity_pos hh
  rw [F,fraction_eq hh,green,abs_div,abs_of_pos (by linarith : 0 < outer h+capacity h)]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans ht

theorem residual (N : ℕ) : Small (N+1) (fun h => F h*H N h-G N h) := by
  obtain ⟨K,p,e⟩ := EdgeCapacity.estimate N
  have small : Small (N+1) (fun h => capacity h*trial N h 0-truncSeries N h (fun j => val (fluxForm j) 0)) := by
    refine ⟨K,p,?_⟩
    filter_upwards [positive,unit_mesh] with h hh cap
    exact (e h hh cap).trans_eq (by rw [show 2*N+2=2*(N+1) by omega])
  have scale := (fits_constant 0 limitValue).bounded.multiply fraction_bounded
  have b : Small (N+1) (fun h => -((limitValue*F h)*(capacity h*trial N h 0-truncSeries N h (fun j => val (fluxForm j) 0)))) := by
    simpa only [Nat.zero_add] using (scale.multiply small).neg
  apply b.congr
  filter_upwards [positive,unit_mesh] with h hh cap
  have lo := (uniform_bounds hh cap).2.2
  have cp := capacity_pos hh
  have idn : F h*(outer h+capacity h)=EndpointParameters.numerator h := by
    rw [F,fraction_eq hh,green,div_mul_cancel₀ _ (by linarith)]
  rw [H,G,T,phi,profile_trace,profile_trace,← idn,trial]
  ring

end
end EdgeBridge
