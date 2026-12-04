import EdgeCorrectors
import EdgeWronskian

/-! Matching the continuous trial profile with the original mesh weights and boundary current. -/
namespace EdgeGrid
open EdgeForms EdgeTaylor EdgeParity EdgeConvolution EdgeCorrectors EndpointParameters EndpointDiscrete
open EndpointVariational Real Finset Filter
open scoped Topology
noncomputable section

def shiftMass (h : ℝ) := exp h+exp (-h)-2
def plusWeight (h t : ℝ) := exp (-(t+h/2))
def minusWeight (h t : ℝ) := exp (-(t-h/2))
def raw (h t : ℝ) (u : ℝ → ℝ) :=
  (shiftMass h+plusWeight h t+minusWeight h t)*u t-plusWeight h t*u (t+h)-minusWeight h t*u (t-h)
def traceCurrent (h : ℝ) (u : ℝ → ℝ) :=
  (exp (h/2)*(u (-h)-u 0)-exp (-h/2)*(u h-u 0))/(2*h)

theorem weights (t h : ℝ) : exp (-t)*exp (-h/2)=plusWeight h t ∧ exp (-t)*exp (h/2)=minusWeight h t := by
  simp only [plusWeight,minusWeight,← exp_add]
  constructor <;> congr 1 <;> ring

theorem mode_stencil (f : Form) (t h : ℝ) : stencil f t h=raw h t (val f) := by
  have p := (weights t h).1
  have m := (weights t h).2
  simp only [stencil,bulk,jump,iterate,pow_zero,one_mul,add_zero,neg_zero,zero_div,exp_zero,
    sub_self,mul_zero,sub_zero,raw,shiftMass,neg_neg,← sub_eq_add_neg]
  linear_combination (val f t-val f (t+h))*p+(val f t-val f (t-h))*m

theorem mode_current (f : Form) (h : ℝ) : current f h=traceCurrent h (val f) := by
  simp only [current,jump,iterate,neg_neg,pow_zero,one_mul,zero_add,traceCurrent]

theorem trial_stencil (N : ℕ) (h t : ℝ) : stencilSum N h t=raw h t (trial N h) := by
  simp only [stencilSum,trial,truncSeries,mode_stencil,raw,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem trial_boundary (N : ℕ) (h : ℝ) : boundarySum N h=traceCurrent h (trial N h) := by
  simp only [boundarySum,trial,truncSeries,mode_current,traceCurrent,← sum_sub_distrib,mul_sum,
    div_eq_mul_inv,sum_mul]
  simp only [← sum_mul]
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem mass_identity {h : ℝ} (hh : 0 < h) : interior h*h=shiftMass h := by
  rw [(coefficients hh 0).2,sigma,EndpointParameters.sinc,sinh_eq,shiftMass]
  have ex : exp h=(exp (h/2))^2 := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  simp only [exp_neg,ex]
  field_simp
  ring

theorem grid_residual {h : ℝ} (hh : 0 < h) (j : ℕ) (u : ℝ → ℝ) :
    h*EndpointVariational.residual (weight h) (interior h) (fun i => u (i*h)) j =
      raw h (((j:ℝ)+1)*h) u := by
  rw [raw,← mass_identity hh]
  simp only [EndpointVariational.residual,EndpointVariational.diff,(coefficients hh j).1,
    (coefficients hh (j+1)).1,Nat.cast_add,Nat.cast_one,plusWeight,minusWeight]
  rw [show ((j:ℝ)+1)*h-h=j*h by ring,show ((j:ℝ)+1)*h-h/2=j*h+h/2 by ring,
    show ((j:ℝ)+1)*h+h=((j:ℝ)+1+1)*h by ring]
  field_simp
  ring

theorem boundary_identity {h : ℝ} (hh : 0 < h) (u : ℝ → ℝ) :
    interior h/2*u 0-weight h 0*(u h-u 0) = traceCurrent h u+raw h 0 u/(2*h) := by
  rw [raw,← mass_identity hh,(coefficients hh 0).1]
  simp only [Nat.cast_zero,zero_mul,zero_add,zero_sub,plusWeight,minusWeight,neg_neg,traceCurrent,neg_div]
  field_simp
  ring

theorem sample_small {h : ℝ} (hh : 0 < h) (N : ℕ) :
    Tendsto (fun j : ℕ => trial N h (j*h)) atTop (𝓝 0) := by
  have grow : Tendsto (fun j : ℕ => (j:ℝ)*h) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have small (f : Form) : Tendsto (val f) atTop (𝓝 0) := by
    obtain ⟨A,_,e⟩ := rapid f 1
    apply squeeze_zero_norm (fun t => by simpa [Real.norm_eq_abs] using e t)
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul A
  have term (i : ℕ) := ((small (family i)).comp grow).const_mul (h^(2*i))
  simpa only [trial,truncSeries,mul_zero,sum_const_zero,Function.comp_apply] using tendsto_finsetSum (range (N+1)) (fun i _ => term i)

end
end EdgeGrid
